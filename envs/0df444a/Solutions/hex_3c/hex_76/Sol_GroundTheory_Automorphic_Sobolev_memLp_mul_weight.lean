-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.memLp_mul_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:24:39.165198+00:00
-- url     : https://prove2.me/submissions/1a1e3f0b-6e3f-45bc-ad18-a9e4df58bfe9

import Mathlib
import Definitions.hex_7a.hex_e0.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocal
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {g : E → ℂ} (hg : g.HasTemperateGrowth) {t K : ℝ} {j : ℕ}
    (hj : (Module.finrank ℝ E : ℝ) < 2 * j + 2 * t)
    (hbound : ∀ ξ, ‖g ξ‖ ≤ K * (1 + ‖ξ‖ ^ 2) ^ (-(j : ℝ) / 2)) :
    MemLp (fun ξ ↦ g ξ * weight (-t) ξ) 2 volume := by
  have hint := (integrable_rpow_neg_one_add_norm_sq (E := E) (μ := (volume : Measure E))
    (r := 2 * j + 2 * t) hj).const_mul (K ^ 2)
  have hmeas : AEStronglyMeasurable (fun ξ ↦ g ξ * weight (-t) ξ) volume :=
    (hg.1.continuous.mul (weight_hasTemperateGrowth (E := E) (-t)).1.continuous).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  refine hint.mono' (hmeas.norm.pow 2) (ae_of_all _ fun ξ ↦ ?_)
  have hp : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_weight, mul_pow]
  calc ‖g ξ‖ ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (-t / 2)) ^ 2
      ≤ (K * (1 + ‖ξ‖ ^ 2) ^ (-(j : ℝ) / 2)) ^ 2 * ((1 + ‖ξ‖ ^ 2) ^ (-t / 2)) ^ 2 := by
        gcongr; exact hbound ξ
    _ = K ^ 2 * (1 + ‖ξ‖ ^ 2) ^ (-(2 * j + 2 * t) / 2) := by
        rw [mul_pow, mul_assoc, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-(j : ℝ) / 2)) 2,
          ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (-t / 2)) 2, ← Real.rpow_mul hp.le,
          ← Real.rpow_mul hp.le, ← Real.rpow_add hp]
        congr 2; push_cast; ring
end GroundTheory.Automorphic.Sobolev
