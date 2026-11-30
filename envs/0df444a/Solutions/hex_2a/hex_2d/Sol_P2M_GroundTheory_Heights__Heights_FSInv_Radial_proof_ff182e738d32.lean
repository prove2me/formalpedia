-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FSInv_Radial_proof_ff182e738d32
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:41:44.676133+00:00
-- url     : https://prove2.me/submissions/3cb2e457-a8fb-4090-b315-5095343d8843

import Mathlib
import Definitions.hex_f2.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_Statements
import Definitions.hex_63.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_FubiniStudyInvariance_PRadial
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_c2.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_integral_complex_norm_pow_div_c13acad093c9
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FSInv
open MeasureTheory
namespace GroundTheory.Heights₂.Heights.FSInv
namespace Radial
theorem _root_.solution : Radial.Statement := by
  intro N s hs
  have hc : 0 < s⁻¹ := inv_pos.2 hs
  obtain ⟨hI, hV⟩ := GroundTheory.Heights₂.Heights.integral_complex_norm_pow_div s⁻¹ hc 0 N
  have hpt : ∀ t : ℂ, ‖t‖ ^ (2 * N) * (1 / (1 + ‖t‖ ^ 2 * s) ^ (N + 2)) =
      (s⁻¹) ^ (N + 2) * (‖t‖ ^ (2 * N) / (s⁻¹ + ‖t‖ ^ 2) ^ (N + 2 + 0)) := by
    intro t
    have h1 : 1 + ‖t‖ ^ 2 * s = s * (s⁻¹ + ‖t‖ ^ 2) := by field_simp
    have h2 : 0 < s⁻¹ + ‖t‖ ^ 2 := by positivity
    rw [h1, mul_pow, add_zero, inv_pow]
    field_simp
  have hnn : 0 ≤ᵐ[volume] fun t : ℂ => (s⁻¹) ^ (N + 2) * (‖t‖ ^ (2 * N) / (s⁻¹ + ‖t‖ ^ 2) ^ (N + 2 + 0)) :=
    Filter.Eventually.of_forall fun t => by positivity
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal (hI.const_mul _) hnn, integral_const_mul, hV,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, add_zero, zero_add, pow_one,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add]
  have hN : (N.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  rw [div_pow, one_pow, show s ^ (N + 2) = s * s ^ (N + 1) by ring]
  field_simp
end Radial
end GroundTheory.Heights₂.Heights.FSInv
