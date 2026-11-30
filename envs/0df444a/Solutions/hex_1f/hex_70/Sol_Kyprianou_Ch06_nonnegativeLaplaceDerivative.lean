-- Prove2me | solution 1 for Kyprianou.Ch06.nonnegativeLaplaceDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:37:36.882531+00:00
-- url     : https://prove2.me/submissions/5299ca4f-a06f-4440-9e2a-0426269cbb5e

import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Tactic.Linarith
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false
theorem solution
    (Q : Measure ℝ) [IsProbabilityMeasure Q] (hs : Q (Iio 0) = 0)
    (q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun a : ℝ => ∫ z, Real.exp (-a*z) ∂Q)
      (-(∫ z, z * Real.exp (-q*z) ∂Q)) q := by
  have hn : ∀ᵐ z ∂Q, 0 ≤ z := by
    rw [ae_iff]
    have he : {z : ℝ | ¬ 0 ≤ z} = Iio 0 := by ext z; simp [not_le]
    rw [he,hs]
  have hsub : Iio (0 : ℝ) ⊆ integrableExpSet (id : ℝ → ℝ) Q := by
    intro t ht
    change Integrable (fun z : ℝ => Real.exp (t * id z)) Q
    apply Integrable.of_bound (C := 1) (by fun_prop)
    filter_upwards [hn] with z hz
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (le_of_lt ht) hz)
  have hinter : -q ∈ interior (integrableExpSet (id : ℝ → ℝ) Q) := by
    rw [mem_interior_iff_mem_nhds]
    exact Filter.mem_of_superset (Iio_mem_nhds (neg_lt_zero.mpr hq)) hsub
  have hd := (hasDerivAt_mgf hinter).comp q (hasDerivAt_id q).neg
  simpa [Function.comp_def, mgf, id_eq] using hd
