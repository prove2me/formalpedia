-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_intervalIntegrable_ratio_331a6a903c9c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:47:15.819958+00:00
-- url     : https://prove2.me/submissions/3405a477-0f34-47eb-bd1e-23201d5f063e

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
import Theorems.hex_c7.hex_40.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centredPrimitive_le_left_a659b11db62b
import Theorems.hex_03.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_abs_centredPrimitive_le_right_7b895c38edf3
import Theorems.hex_93.hex_50.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_continuous_centredPrimitive_e0861e822136
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
namespace GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
theorem _root_.solution (a b : ℕ) :
    IntervalIntegrable (fun c : ℝ => centredPrimitive (Polynomial.X ^ a) c *
      centredPrimitive (Polynomial.X ^ b) c / (1 - c ^ 2)) volume (-1) 1 := by
  refine IntervalIntegrable.mono_fun' (g := fun _ => (4 : ℝ)) intervalIntegrable_const ?_ ?_
  · exact (((continuous_centredPrimitive a).mul (continuous_centredPrimitive b)).measurable.div
      (by fun_prop)).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun c hc => ?_)
    rw [Set.uIoc_of_le (by norm_num)] at hc
    have hc' : c ∈ Set.Icc (-1 : ℝ) 1 := ⟨hc.1.le, hc.2⟩
    dsimp only
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ 1 - c ^ 2 by nlinarith [hc'.1, hc'.2]) with h | h
    · simp [← h]
    · rw [Real.norm_eq_abs, abs_div, abs_of_pos h, div_le_iff₀ h, abs_mul]
      calc |centredPrimitive (Polynomial.X ^ a) c| * |centredPrimitive (Polynomial.X ^ b) c|
          ≤ (2 * (c + 1)) * (2 * (1 - c)) :=
            mul_le_mul (abs_centredPrimitive_le_left a hc') (abs_centredPrimitive_le_right b hc')
              (abs_nonneg _) (by linarith [hc'.1])
        _ = 4 * (1 - c ^ 2) := by ring
end GroundTheory.Heights₂.Heights.FlagBundles.FibreConstantClosedForm
