-- Prove2me | solution 1 for V7.Stage3BelowTwoS3F.normalized_convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:13:07.146042+00:00
-- url     : https://prove2.me/submissions/59ac4e20-7254-43d3-b771-b4941ae18194

import Definitions.hex_6e.hex_57.Def_V7_Proofs_Stage3BelowTwoS3F_Ledger
import Definitions.hex_64.hex_1c.Def_V7_Proofs_Stage3BelowTwoS3F_Normalization
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_bf.hex_d2.Thm_V7_Stage3BelowTwoS3F_chainChecks_length
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.chainChecks_length
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt



set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
namespace V7.Stage3BelowTwoS3F
theorem _root_.solution (inst : PositiveInstance p d x0)
    (c : Point d) {M D : ℝ} (hM : 0 < M) (hD : 0 < D) :
    O3.IsConvexObjective (normalizedPairOracle c M D inst.oracle).value := by
  unfold O3.IsConvexObjective
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  dsimp [normalizedPairOracle]
  have hconvAll := inst.convex
  unfold O3.IsConvexObjective at hconvAll
  have hconv := hconvAll.2 (Set.mem_univ (c + D • x))
    (Set.mem_univ (c + D • y)) ha hb hab
  have harg : c + D • (a • x + b • y) =
      a • (c + D • x) + b • (c + D • y) := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hc := congrArg (fun t : ℝ => t * c i) hab
    nlinarith
  rw [harg]
  have hden : 0 < M * D ^ (2 : ℕ) := mul_pos hM (sq_pos_of_pos hD)
  rw [div_le_iff₀ hden]
  have hcst : a * ((inst.oracle.value (c + D • x) - inst.oracle.value c) /
        (M * D ^ (2 : ℕ))) +
      b * ((inst.oracle.value (c + D • y) - inst.oracle.value c) /
        (M * D ^ (2 : ℕ))) =
      (a * inst.oracle.value (c + D • x) + b * inst.oracle.value (c + D • y) -
        inst.oracle.value c) / (M * D ^ (2 : ℕ)) := by
    field_simp [hden.ne']
    have hc := congrArg (fun t : ℝ => t * inst.oracle.value c) hab
    nlinarith
  rw [hcst]
  rw [div_mul_cancel₀ _ hden.ne']
  exact sub_le_sub_right hconv (inst.oracle.value c)
end V7.Stage3BelowTwoS3F
