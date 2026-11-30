-- Prove2me | solution 1 for mme_schonhage_pan_Phi_coeff_twelve_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-08-24T04:07:16.807424+00:00
-- url     : https://prove2.me/submissions/56dff3bb-1f72-4963-b061-be2650abe07b

import Definitions.hex_32.hex_0e.Def_mme_schonhage_pan_certificate
import Theorems.hex_a5.hex_cf.Thm_mme_schonhage_pan_Phi_coeff_repr
import Theorems.hex_7d.hex_30.Thm_mme_schonhage_pan_fullPoly_coeff_twelve
import Theorems.hex_57.hex_ec.Thm_mme_schonhage_pan_targetTensor_repr
import Theorems.hex_d8.hex_df.Thm_mme_schonhage_pan_targetTensor_eq_Xobj_t

open MME PiTensorProduct BigOperators

universe u

theorem solution {K : Type u} [Field K] :
    (PanLeanBridge.Phi (K := K)).coeff 12 =
      (PanLeanBridge.Xobj (K := K)).t := by
  have htarget :
      (PanLeanBridge.Phi (K := K)).coeff 12 =
        PanLeanBridge.targetTensor (K := K) := by
    apply (PanLeanBridge.tensorBasis (K := K)).repr.injective
    ext q
    rw [mme_schonhage_pan_Phi_coeff_repr,
      mme_schonhage_pan_targetTensor_repr]
    exact mme_schonhage_pan_fullPoly_coeff_twelve (q 0) (q 1) (q 2)
  rw [htarget, mme_schonhage_pan_targetTensor_eq_Xobj_t]
