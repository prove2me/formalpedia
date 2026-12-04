-- Prove2me | solution 1 for ChachaPolyBoringssl.goalOk_chacha20_xchacha20_poly1305_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-04T15:45:38.509838+00:00
-- url     : https://prove2.me/submissions/6d1da99e-dc0d-46d1-ba14-657f63b75743
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_63.hex_96.Thm_ChachaPolyBoringssl_nonVacuous_v2
import Theorems.hex_71.hex_b6.Thm_ChachaPolyBoringssl_publicOkAll_ERR_get_error_clear_error_initOk_v2
import Theorems.hex_f7.hex_1d.Thm_ChachaPolyBoringssl_publicOkAll_queries_v2
import Theorems.hex_2d.hex_62.Thm_ChachaPolyBoringssl_publicOkAll_lifecycle_v2
import Theorems.hex_7a.hex_b7.Thm_ChachaPolyBoringssl_publicOk_seal_family_v2
import Theorems.hex_63.hex_b6.Thm_ChachaPolyBoringssl_publicOk_open_family_v2

open ChachaPolyBoringssl ChachaPolyBoringsslV2 in
theorem apiOk_of_milestones (k : Kind) : ApiOk k repC := by
  have herr := ChachaPolyBoringssl.publicOkAll_ERR_get_error_clear_error_initOk_v2
  obtain ⟨hget, hklen, hnlen, hovh, htag, haead, hiv, htl⟩ := ChachaPolyBoringssl.publicOkAll_queries_v2 k
  obtain ⟨hzero, hinit, hinitd, hclean, hnew, hfree⟩ := ChachaPolyBoringssl.publicOkAll_lifecycle_v2 k
  obtain ⟨hsealv, hscat, hseal⟩ := ChachaPolyBoringssl.publicOk_seal_family_v2 k
  obtain ⟨hopdet, hopv, hopen, hgather⟩ := ChachaPolyBoringssl.publicOk_open_family_v2 k
  exact ⟨hget, hklen, hnlen, hovh, htag, hzero, hnew, hfree, hinit, hinitd, hclean,
    hseal, hopen, hscat, hgather, hsealv, hopv, hopdet, haead, hiv, htl, herr.2.1, herr.2.2⟩

open ChachaPolyBoringssl ChachaPolyBoringsslV2 in
theorem solution : GoalOk :=
  ⟨ChachaPolyBoringssl.nonVacuous_v2, repC,
    ChachaPolyBoringssl.publicOkAll_ERR_get_error_clear_error_initOk_v2.1,
    apiOk_of_milestones .chacha, apiOk_of_milestones .xchacha⟩
