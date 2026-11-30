-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5A2Envelope.signedLpSymmetry_column_abs_at_index
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T17:03:04.938702+00:00
-- url     : https://prove2.me/submissions/f792808b-4fc1-4ea2-9eb2-e4d91d5cca6e

import Definitions.hex_95.hex_a1.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryLinearization
import Definitions.hex_38.hex_92.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_SymmetryClassification
import Theorems.hex_b3.hex_d0.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_lpPower
import Theorems.hex_6c.hex_12.Thm_V7_Stage5AboveTwoLowerS5A2Envelope_signedLpSymmetry_column_off_index
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5A2Envelope
open scoped BigOperators
open Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLowerS5A2Envelope
theorem _root_.solution {p : ℝ} (hp : 2 < p)
    {Q Qdual : Point d → Point d} (hsym : SignedLpSymmetry p Q Qdual)
    (i : Fin d) :
    |Q (coordinateUnit i) (signedLpColumnIndex hp Q Qdual hsym i)| = 1 := by
  have hpower := signedLpSymmetry_lpPower hp hsym (coordinateUnit i)
  have hsum : ∑ k, |Q (coordinateUnit i) k| ^ p = 1 := by
    change (∑ k, |Q (coordinateUnit i) k| ^ p) =
      O3.lpPower p (coordinateUnit i) at hpower
    rw [lpPower_coordinateUnit p (by linarith) i] at hpower
    exact hpower
  have hsingle : |Q (coordinateUnit i)
      (signedLpColumnIndex hp Q Qdual hsym i)| ^ p = 1 := by
    rw [← hsum]
    symm
    apply Finset.sum_eq_single (signedLpColumnIndex hp Q Qdual hsym i)
    · intro k _ hk
      rw [signedLpSymmetry_column_off_index hp hsym hk]
      simp [Real.zero_rpow (by linarith : p ≠ 0)]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have honepow : (1 : ℝ) ^ p = 1 := Real.one_rpow _
  exact (Real.rpow_left_inj (abs_nonneg _) zero_le_one
    (by linarith : p ≠ 0)).mp (by simpa [honepow] using hsingle)
end V7.Stage5AboveTwoLowerS5A2Envelope
