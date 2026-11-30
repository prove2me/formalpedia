-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.signedMixtureMomentConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:39:52.312202+00:00
-- url     : https://prove2.me/submissions/e3822758-938b-4a4e-9d36-4c58c5c3356d

import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Transfer real transform convergence to nonnegative integrals and add the negative-coefficient correction measure. The positive and negative parts of the coefficient recombine algebraically. -/
theorem solution
    (N : ℝ → FiniteMeasure ℝ) (B D : FiniteMeasure ℝ)
    (L : ℝ → ℝ → ℝ) (q k : ℝ → ℝ) (m c r : ℝ)
    (hL : ∀ b : ℝ, 0 ≤ b → Tendsto (L b) atTop
      (nhds (m+c*q b+r*k b)))
    (hn : ∀ b : ℝ, 0 ≤ b → 0 ≤ m+c*q b+r*k b)
    (hq : ∀ b : ℝ, 0 ≤ b → 0 ≤ q b)
    (hN : ∀ b : ℝ, 0 ≤ b → ∀ᶠ x in atTop,
      (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(N x : Measure ℝ)) =
        ENNReal.ofReal (L b x))
    (hB : ∀ b : ℝ, 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(B : Measure ℝ)) =
        ENNReal.ofReal (m+max c 0*q b+r*k b))
    (hD : ∀ b : ℝ, 0 ≤ b →
      (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂(D : Measure ℝ)) =
        ENNReal.ofReal (max (-c) 0*q b)) :
    ∀ n : ℕ, Tendsto
      (fun x => (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(N x : Measure ℝ)) +
        (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(D : Measure ℝ)))
      atTop (nhds (∫⁻ z, ENNReal.ofReal (Real.exp (-(n : ℝ)*z)) ∂(B : Measure ℝ))) := by
  intro n
  let b : ℝ := n
  have hb : 0 ≤ b := Nat.cast_nonneg n
  have hmax : c+max (-c) 0 = max c 0 := by
    rcases le_total 0 c with hc | hc
    · rw [max_eq_right (neg_nonpos.mpr hc),max_eq_left hc,add_zero]
    · rw [max_eq_left (neg_nonneg.mpr hc),max_eq_right hc]
      ring
  have hEq : (m+c*q b+r*k b) + max (-c) 0*q b =
      m+max c 0*q b+r*k b := by
    rw [← hmax]
    ring
  have h := (ENNReal.continuous_ofReal.tendsto _).comp (hL b hb)
  have h' := h.add_const (ENNReal.ofReal (max (-c) 0*q b))
  rw [← ENNReal.ofReal_add (hn b hb) (mul_nonneg (le_max_right _ _) (hq b hb)),
    hEq, ← hB b hb] at h'
  rw [← hD b hb] at h'
  apply h'.congr'
  filter_upwards [hN b hb] with x hx
  rw [hx]
  rfl
