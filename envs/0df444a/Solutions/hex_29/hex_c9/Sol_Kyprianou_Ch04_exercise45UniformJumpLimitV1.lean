-- Prove2me | solution 1 for Kyprianou.Ch04.exercise45UniformJumpLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:56:55.339517+00:00
-- url     : https://prove2.me/submissions/dddf4041-f72a-4731-861b-8e230c6e58cc

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal Topology
set_option autoImplicit false

/-- Uniform approximation on a compact interval preserves the limit of jump sizes. -/
theorem solution (F : ℕ → NNReal → ℝ) (f : NNReal → ℝ)
    (T t : NNReal) (ht : 0 < t) (htT : t ≤ T) (L : ℕ → ℝ) (l : ℝ)
    (hF : ∀ n, Tendsto (F n) (nhdsWithin t (Iio t)) (nhds (L n)))
    (hf : Tendsto f (nhdsWithin t (Iio t)) (nhds l))
    (hu : ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∀ s : NNReal, s ≤ T → |F n s - f s| < δ) :
    Tendsto (fun n => F n t - L n) atTop (nhds (f t - l)) := by
  letI : (nhdsWithin t (Iio t)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀,hn⟩ := hu (ε / 3) (by positivity)
  refine ⟨n₀,fun n hn₀ => ?_⟩
  have hclose : |L n - l| ≤ ε / 3 := by
    apply le_of_tendsto ((hF n).sub hf).abs
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hn n hn₀ s ((mem_Iio.mp hs).le.trans htT)).le
  rw [Real.dist_eq]
  calc
    |F n t - L n - (f t - l)| = |(F n t - f t) + (l - L n)| := by
      congr 1
      ring
    _ ≤ |F n t - f t| + |l - L n| := abs_add_le _ _
    _ < ε := by rw [abs_sub_comm l (L n)]; linarith [hn n hn₀ t htT]
