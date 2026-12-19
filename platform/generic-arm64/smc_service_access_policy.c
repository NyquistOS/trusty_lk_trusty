/*
 * Copyright (c) 2019 Google Inc. All rights reserved
 *
 * Permission is hereby granted, free of charge, to any person obtaining
 * a copy of this software and associated documentation files
 * (the "Software"), to deal in the Software without restriction,
 * including without limitation the rights to use, copy, modify, merge,
 * publish, distribute, sublicense, and/or sell copies of the Software,
 * and to permit persons to whom the Software is furnished to do so,
 * subject to the following conditions:
 *
 * The above copyright notice and this permission notice shall be
 * included in all copies or substantial portions of the Software.
 *
 * THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
 * EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
 * MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT.
 * IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY
 * CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT,
 * TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE
 * SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
 */

#include <err.h>
#include <interface/smc/smc.h>
#include <lib/smc/smc_test.h>
#include <lib/trusty/trusty_app.h>
#include <services/smc/acl.h>
#include <stdbool.h>
#include <string.h>
#include <uapi/trusty_uuid.h>

/* SMC test UUID : {3c321776-548e-4978-b676-843cbf1073e5} */
static struct uuid smc_test_uuid = {
        0x3c321776,
        0x548e,
        0x4978,
        {0xb6, 0x76, 0x84, 0x3c, 0xbf, 0x10, 0x73, 0xe5},
};

static bool equal_uuid(const struct uuid* a, const struct uuid* b) {
    return memcmp(a, b, sizeof(struct uuid)) == 0;
}

#if defined(WITH_MTK_DEVICE_KEY) && WITH_MTK_DEVICE_KEY
/*
 * MediaTek MT6765 device-key access policy.
 *
 * BL31 exposes the device's hardware-unique key through the MediaTek SiP
 * fast SMC MT6765_SIP_TEE_GET_KEY (0xc2000600), which only answers secure
 * callers. The hwcrypto TA fetches the key once at start-up through the
 * kernel smc service to seed its key derivation. Restrict that SMC to the
 * hwcrypto TA, and only for the DEVICE key id (0); no other SMC and no
 * other caller may reach it through the smc service.
 */
#define MT6765_SIP_TEE_GET_KEY 0xc2000600U
#define MT6765_TEE_KEY_DEVICE 0U

/* hwcrypto TA UUID: 23fe5938-ccd5-4a78-8baf-0f3d05ffc2df (GEN_HWCRYPTO_UUID) */
static const struct uuid mtk_hwcrypto_uuid = {
        0x23fe5938,
        0xccd5,
        0x4a78,
        {0x8b, 0xaf, 0x0f, 0x3d, 0x05, 0xff, 0xc2, 0xdf},
};

static int mtk_device_key_access_policy(uint32_t smc_nr) {
    if (smc_nr == MT6765_SIP_TEE_GET_KEY) {
        return NO_ERROR;
    }
    return ERR_ACCESS_DENIED;
}

static int mtk_device_key_request_check(uint32_t smc_nr,
                                        const struct uuid* uuid,
                                        const struct smc_msg* request) {
    if (smc_nr != MT6765_SIP_TEE_GET_KEY) {
        return ERR_ACCESS_DENIED;
    }
    /* params[1] is the key id; only the DEVICE key may be requested. */
    if (request->params[1] != MT6765_TEE_KEY_DEVICE) {
        return ERR_INVALID_ARGS;
    }
    return NO_ERROR;
}
#endif /* WITH_MTK_DEVICE_KEY */

#if defined(WITH_MTK_BOOT_INFO) && WITH_MTK_BOOT_INFO
/*
 * The root of trust the bootloader committed to BL31, for KeyMint only
 * (trusty/hardware/mediatek/lib/keymint_boot_info).
 */
#define MT6765_SIP_TEE_GET_BOOT_INFO 0xc2000603U

static const struct uuid keymint_uuid = {
        0x5f902ace,
        0x5e5c,
        0x4cd8,
        {0xae, 0x54, 0x87, 0xb8, 0x8c, 0x22, 0xdd, 0xaf},
};

static int mtk_boot_info_access_policy(uint32_t smc_nr) {
    if (smc_nr == MT6765_SIP_TEE_GET_BOOT_INFO) {
        return NO_ERROR;
    }
    return ERR_ACCESS_DENIED;
}

static int mtk_boot_info_request_check(uint32_t smc_nr,
                                       const struct uuid* uuid,
                                       const struct smc_msg* request) {
    if (smc_nr != MT6765_SIP_TEE_GET_BOOT_INFO) {
        return ERR_ACCESS_DENIED;
    }
    return NO_ERROR;
}
#endif /* WITH_MTK_BOOT_INFO */

static int smc_test_access_policy(uint32_t smc_nr) {
    /*
     * SMC_FC_ECHO_ONE_ARG and SMC_FC64_ECHO_ONE_ARG used to test that we
     * can limit access to smcs.
     */
    if (smc_nr == SMC_FC_ECHO_ONE_ARG || smc_nr == SMC_FC64_ECHO_ONE_ARG)
        return ERR_ACCESS_DENIED;

    /* SMC test has unrestricted access to all other SMCs. */
    return NO_ERROR;
}

static int default_access_policy(uint32_t smc_nr) {
    return ERR_ACCESS_DENIED;
}

static int smc_test_request_check(uint32_t smc_nr,
                                  const struct uuid* uuid,
                                  const struct smc_msg* request) {
    if ((smc_nr == SMC_FC_ECHO_THREE_ARGS ||
         smc_nr == SMC_FC64_ECHO_THREE_ARGS) &&
        request->params[1] != SMC_ACCESS_CONTROL_ALLOW_ARGS) {
        /*
         * SMC_FC64_ECHO_THREE_ARGS is used to test that we can validate the
         * arguments of a smcall.
         */
        if (request->params[1] == SMC_ACCESS_CONTROL_VALIDATE_ARGS) {
            /*
             * If first param is SMC_ACCESS_CONTROL_VALIDATE_ARGS, second param
             * must be a physical address that requesting app prepared for dma.
             */
            paddr_t paddr = request->params[2];
            if (!paddr || !trusty_uuid_dma_is_allowed(uuid, paddr)) {
                return ERR_INVALID_ARGS;
            }
            return NO_ERROR;
        }
        return ERR_INVALID_ARGS;
    }

    /* SMC test is allowed to make any other request. */
    return NO_ERROR;
}

static int default_request_check(uint32_t smc_nr,
                                 const struct uuid* uuid,
                                 const struct smc_msg* request) {
    return ERR_ACCESS_DENIED;
}

void smc_load_access_policy(const struct uuid* uuid,
                            struct smc_access_policy* policy) {
    /* On QEMU builds, only SMC test can have access to SMC service. */
    if (equal_uuid(uuid, &smc_test_uuid)) {
        policy->check_access = smc_test_access_policy;
        policy->check_request = smc_test_request_check;
        return;
    }
#if defined(WITH_MTK_DEVICE_KEY) && WITH_MTK_DEVICE_KEY
    if (equal_uuid(uuid, &mtk_hwcrypto_uuid)) {
        policy->check_access = mtk_device_key_access_policy;
        policy->check_request = mtk_device_key_request_check;
        return;
    }
#endif /* WITH_MTK_DEVICE_KEY */
#if defined(WITH_MTK_BOOT_INFO) && WITH_MTK_BOOT_INFO
    if (equal_uuid(uuid, &keymint_uuid)) {
        policy->check_access = mtk_boot_info_access_policy;
        policy->check_request = mtk_boot_info_request_check;
        return;
    }
#endif /* WITH_MTK_BOOT_INFO */
    policy->check_access = default_access_policy;
    policy->check_request = default_request_check;
}
