-- Prove2me | solution 1 for Young.Hybrid.norm_fourier_le_integral_norm
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:22:49.100793+00:00
-- url     : https://prove2.me/submissions/f964396a-e829-4269-941a-5fb72369739b

import Mathlib

/-!
# Compatibility lemmas for the Prove2Me port

Two lemmas from a newer Mathlib than the one on Prove2Me (0df444a), proved here so that the
formalisation builds against the platform's Mathlib.
-/

open scoped FourierTransform ContDiff
open MeasureTheory

namespace Young.Hybrid





end Young.Hybrid



open scoped FourierTransform ContDiff
open MeasureTheory

/-- The uniform norm of the Fourier transform of `f` is bounded by the `L¹` norm of `f`. -/
theorem solution {V E : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (f : V → E) (w : V) : ‖𝓕 f w‖ ≤ ∫ v, ‖f v‖ := by
  rw [Real.fourier_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp [Circle.norm_smul]
