-- Prove2me | solution 1 for GlobalTheory.ParamSchwartz.contDiff_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:21.394249+00:00
-- url     : https://prove2.me/submissions/3aacb571-c03a-4c43-a0ce-a98a73f75033

import Mathlib
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
import Theorems.hex_db.hex_61.Thm_GlobalTheory_ParamSchwartz_hasFDerivAt_integral_iter
import Theorems.hex_d1.hex_f8.Thm_GlobalTheory_ParamSchwartz_iteratedFDeriv_integral_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ParamSchwartz
variable {Ω E F' : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
namespace GlobalTheory.ParamSchwartz
theorem _root_.solution (g : Ω → E → F') (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (hmeas : ∀ (n : ℕ) y, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (g t) y) μ)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Integrable (b n) μ)
    (hbd : ∀ n t y, ‖iteratedFDeriv ℝ n (g t) y‖ ≤ b n t) :
    ContDiff ℝ ∞ (fun y => ∫ t, g t y ∂μ) := by
  refine contDiff_of_differentiable_iteratedFDeriv fun k _ => ?_
  rw [iteratedFDeriv_integral_eq g hg hmeas b hb hbd k]
  exact fun y => (hasFDerivAt_integral_iter g hg hmeas b hb hbd k y).differentiableAt
end GlobalTheory.ParamSchwartz
