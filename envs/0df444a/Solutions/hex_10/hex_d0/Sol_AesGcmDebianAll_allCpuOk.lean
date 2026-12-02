-- Prove2me | solution 1 for AesGcmDebianAll.allCpuOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:41:53.109957+00:00
-- url     : https://prove2.me/submissions/3e40ccd4-6415-4c4c-bdec-38a0f595f4bc

import Theorems.hex_db.hex_9e.Thm_AesGcmDebianAll_startupOk
import Theorems.hex_f7.hex_7c.Thm_AesGcmDebianAll_tablesOk
import Theorems.hex_7f.hex_df.Thm_AesGcmDebianAll_publicOk_ossl_prov_aes_hw_gcm
import Theorems.hex_c5.hex_8d.Thm_AesGcmDebianAll_exists_gcmOk
import Theorems.hex_52.hex_bb.Thm_AesGcmDebianAll_internalOk_armv8_aes_gcm_initkey_of_gcmOk
import Theorems.hex_9b.hex_13.Thm_AesGcmDebianAll_internalOk_aes_gcm_initkey_of_gcmOk
import Theorems.hex_1b.hex_ef.Thm_AesGcmDebianAll_internalOk_generic_aes_gcm_cipher_update_of_gcmOk
import Theorems.hex_1b.hex_ff.Thm_AesGcmDebianAll_publicOk_ossl_gcm_setiv_of_gcm128_setiv
import Theorems.hex_3a.hex_c0.Thm_AesGcmDebianAll_publicOk_ossl_gcm_aad_update_of_gcm128_aad
import Theorems.hex_d9.hex_f9.Thm_AesGcmDebianAll_publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag
import Theorems.hex_71.hex_5c.Thm_AesGcmDebianAll_publicOk_ossl_gcm_one_shot_of_aad_update_cipher_update_final

open AesGcmDebianAll in
theorem solution : AllCpuOk := by
  obtain ⟨Rep, hGcm⟩ := AesGcmDebianAll.exists_gcmOk
  have hupd := AesGcmDebianAll.internalOk_generic_aes_gcm_cipher_update_of_gcmOk Rep hGcm
  have hG := hGcm
  obtain ⟨_, _, _, hsetiv, haad, _, _, _, _, hfin, htag, _⟩ := hG
  have hA := AesGcmDebianAll.publicOk_ossl_gcm_aad_update_of_gcm128_aad Rep haad
  have hF := AesGcmDebianAll.publicOk_ossl_gcm_cipher_final_of_gcm128_finish_tag Rep hfin htag
  refine ⟨AesGcmDebianAll.startupOk, AesGcmDebianAll.tablesOk,
    AesGcmDebianAll.publicOk_ossl_prov_aes_hw_gcm, provRepOf Rep, ?_⟩
  exact ⟨AesGcmDebianAll.internalOk_armv8_aes_gcm_initkey_of_gcmOk Rep hGcm,
    AesGcmDebianAll.internalOk_aes_gcm_initkey_of_gcmOk Rep hGcm,
    AesGcmDebianAll.publicOk_ossl_gcm_setiv_of_gcm128_setiv Rep hsetiv, hA, hupd, hF,
    AesGcmDebianAll.publicOk_ossl_gcm_one_shot_of_aad_update_cipher_update_final Rep hA hupd hF⟩
