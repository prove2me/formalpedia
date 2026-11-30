-- Prove2me | solution 1 for GlobalTheory.T.integral_segment_eq_parallelogram_sides
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:35:29.468469+00:00
-- url     : https://prove2.me/submissions/ec3bb6b2-43ef-4d37-ba2d-aa7c8dae5707

import Mathlib
import Definitions.hex_96.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CauchyParallelogramUpperHalfPlane
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CauchyParallelogramUpperHalfPlaneStatement
import Theorems.hex_55.hex_47.Thm_GlobalTheory_cauchy_parallelogram_upper_half_plane


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℂ → ℂ) (τ : ℂ) (S : ℝ), DifferentiableOn ℂ g {z : ℂ | 0 < z.im} → 0 < τ.im → 0 ≤ S →
    (τ - Complex.I) * ∫ t in (0:ℝ)..1, g (Complex.I + t * (τ - Complex.I)) =
      Complex.I * (∫ s in (0:ℝ)..S, g (Complex.I + s * Complex.I)) -
        Complex.I * (∫ s in (0:ℝ)..S, g (τ + s * Complex.I)) +
        (τ - Complex.I) * ∫ t in (0:ℝ)..1, g (Complex.I + t * (τ - Complex.I) + S * Complex.I) := by
  first | exact @GlobalTheory.cauchy_parallelogram_upper_half_plane | exact GlobalTheory.cauchy_parallelogram_upper_half_plane | (intros; apply GlobalTheory.cauchy_parallelogram_upper_half_plane <;> assumption)
end _root_.GlobalTheory.T
