-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.signedKernelTailCorrection
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:40:02.458096+00:00
-- url     : https://prove2.me/submissions/6905cc78-a347-4e42-b65f-5f2814b08e66

import Theorems.hex_bd.hex_10.Thm_Kyprianou_Ch05_WorkerF_signedLaplaceTailLimit
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Signed Laplace convergence makes all corrected positive tails nonnegative. Removing their positive exponential factor and sending the threshold to infinity forces the constant coefficient to be nonnegative, so the correction measure has zero positive tails. -/
theorem solution
    (N : ℝ → FiniteMeasure ℝ) (B D : FiniteMeasure ℝ) (C : ℝ≥0)
    (a c r : ℝ) (ha : 0 < a) (J : ℝ → ℝ)
    (hJ : Tendsto J atTop (nhds 0))
    (hmass : ∀ᶠ x in atTop, (N x).mass ≤ C)
    (hs : ∀ᶠ x in atTop, (N x : Measure ℝ) (Iio 0) = 0)
    (hB : (B : Measure ℝ) (Iio 0) = 0) (hD : (D : Measure ℝ) (Iio 0) = 0)
    (hL : ∀ n : ℕ, Tendsto
      (fun x => (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(N x : Measure ℝ)) +
        (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(D : Measure ℝ)))
      atTop (nhds (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(B : Measure ℝ))))
    (hAtom : ∀ u : ℝ, 0 < u → (B : Measure ℝ) {u} = 0)
    (hBt : ∀ u : ℝ, 0 < u → ((B : Measure ℝ) (Ioi u)).toReal =
      Real.exp (-a*u)*(max c 0+r*J u))
    (hDt : ∀ u : ℝ, 0 < u → ((D : Measure ℝ) (Ioi u)).toReal =
      Real.exp (-a*u)*max (-c) 0) :
    0 ≤ c ∧ ∀ u : ℝ, 0 < u →
      Tendsto (fun x => ((N x : Measure ℝ) (Ioi u)).toReal) atTop
        (nhds (((B : Measure ℝ) (Ioi u)).toReal)) := by
  have ht (u : ℝ) (hu : 0 < u) :=
    Kyprianou.Ch05.WorkerF.signedLaplaceTailLimit N B D C hmass hs hB hD hL
      u (hAtom u hu)
  have hmax : max c 0 - max (-c) 0 = c := by
    rcases le_total 0 c with hc | hc
    · rw [max_eq_left hc, max_eq_right (neg_nonpos.mpr hc), sub_zero]
    · rw [max_eq_right hc, max_eq_left (neg_nonneg.mpr hc)]
      ring
  have hpos : ∀ᶠ u : ℝ in atTop, 0 ≤ c+r*J u := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have h := (ht u hu).2
    rw [hBt u hu,hDt u hu, ← mul_sub] at h
    have hEq : max c 0+r*J u-max (-c) 0 = c+r*J u := by linarith
    rw [hEq] at h
    exact nonneg_of_mul_nonneg_right h (Real.exp_pos _)
  have hlim : Tendsto (fun u => c+r*J u) atTop (nhds c) := by
    have hc : Tendsto (fun _ : ℝ => c) atTop (nhds c) := tendsto_const_nhds
    simpa using hc.add (hJ.const_mul r)
  have hc : 0 ≤ c := ge_of_tendsto hlim hpos
  refine ⟨hc,fun u hu => ?_⟩
  have h := (ht u hu).1
  rw [hDt u hu,max_eq_right (neg_nonpos.mpr hc),mul_zero,sub_zero] at h
  exact h
