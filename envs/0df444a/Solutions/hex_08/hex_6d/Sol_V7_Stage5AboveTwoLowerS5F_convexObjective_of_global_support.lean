-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.convexObjective_of_global_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:16:56.420346+00:00
-- url     : https://prove2.me/submissions/16a210cb-7d4a-454d-9e75-381e99ecfbd4

import Definitions.hex_e6.hex_fd.Def_V7_Proofs_Stage5AboveTwoLowerS5F_CompletionData
import Definitions.hex_c8.hex_d8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_ObjectiveData
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_30.hex_e2.Thm_O3_Stage2RouteD_pairing_add_right
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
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
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_succ
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_zero



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLowerS5A2Envelope
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (f : Point d → ℝ) (g : Point d → Point d)
    (hsupport : ∀ x y, f x + pairing (g x) (y - x) ≤ f y) :
    O3.IsConvexObjective f := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let z : Point d := a • x + b • y
  have hx := hsupport z x
  have hy := hsupport z y
  have hcombine := add_le_add (mul_le_mul_of_nonneg_left hx ha)
    (mul_le_mul_of_nonneg_left hy hb)
  have hpair : a * pairing (g z) (x - z) + b * pairing (g z) (y - z) = 0 := by
    rw [← O3.Stage2RouteD.pairing_smul_right,
      ← O3.Stage2RouteD.pairing_smul_right,
      ← O3.Stage2RouteD.pairing_add_right]
    have hvec : a • (x - z) + b • (y - z) = 0 := by
      dsimp [z]
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
        Pi.zero_apply]
      have hx := congrArg (fun c : ℝ => c * x i) hab
      have hy := congrArg (fun c : ℝ => c * y i) hab
      nlinarith
    rw [hvec]
    change (∑ i, g z i * (0 : Point d) i) = 0
    simp
  dsimp [z] at hcombine ⊢
  rw [show a * (f (a • x + b • y) + pairing (g (a • x + b • y))
      (x - (a • x + b • y))) +
      b * (f (a • x + b • y) + pairing (g (a • x + b • y))
        (y - (a • x + b • y))) =
      (a + b) * f (a • x + b • y) +
        (a * pairing (g z) (x - z) + b * pairing (g z) (y - z)) by
      dsimp [z]; ring] at hcombine
  rw [hab, one_mul, hpair, add_zero] at hcombine
  exact hcombine
end V7.Stage5AboveTwoLowerS5F
