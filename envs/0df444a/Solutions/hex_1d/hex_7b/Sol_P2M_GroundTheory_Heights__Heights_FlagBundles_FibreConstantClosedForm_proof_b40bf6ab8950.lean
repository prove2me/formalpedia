-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_proof_b40bf6ab8950
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:07:02.785588+00:00
-- url     : https://prove2.me/submissions/091b974e-ef94-49eb-a772-03e26cf79791

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_8f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PFibreConstantClosedForm
import Theorems.hex_63.hex_ab.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_isum_efb450b387f7
import Theorems.hex_a3.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_bilinear_extended_b16cf61456db
import Theorems.hex_cc.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_gHat_div_b51ed9e59473
import Theorems.hex_a1.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_FibreConstantClosedForm_integral_even_pow_03bf5a31b4b9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MvPolynomial MeasureTheory Finset
open scoped InnerProductSpace
noncomputable section
open FibreConstantClosedForm
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace FibreConstantClosedForm
theorem _root_.solution (h0 : ZonalBilinearFormula.Statement)
    (h1 : GHatIdentity.Statement) : FibreConstantClosedForm.Statement := by
  have key : ∀ k : ℕ, fibreConstant k = -(1 / 2) * ∑ j ∈ Finset.range k, (1 : ℝ) / (2 * j + 1) := by
    intro k
    rw [fibreConstant, bilinear_extended h0, (h1 k).1]
    simp_rw [(h1 k).2, gHat_div]
    rw [intervalIntegral.integral_sub ((by fun_prop : Continuous fun c : ℝ =>
        ∑ j ∈ Finset.range k, c ^ (2 * j)).intervalIntegrable _ _) intervalIntegrable_const,
      isum _ _ _ _ (fun j _ => by fun_prop), intervalIntegral.integral_const]
    simp_rw [integral_even_pow]
    have : ∑ j ∈ Finset.range k, (2 : ℝ) / (2 * j + 1) =
        2 * ∑ j ∈ Finset.range k, (1 : ℝ) / (2 * j + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [this, smul_eq_mul]
    ring
  refine ⟨key, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [key] <;> norm_num [Finset.sum_range_succ]
end FibreConstantClosedForm
end GroundTheory.Heights₂.Heights.FlagBundles
