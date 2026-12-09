-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.slidingChronologicalGradientLimit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:00:02.303429+00:00
-- url     : https://prove2.me/submissions/3f57dad6-8a26-47f2-bab5-0d8456d3a7d2

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Set MeasureTheory
open scoped Topology
set_option autoImplicit false
noncomputable section

theorem solution (h : ℕ → ℝ) (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    (X D d : ℝ → ℝ) (hd : Continuous d)
    (x t v u : ℝ) (hv : v ∈ Ioo (0:ℝ) 1) (r : ℝ)
    (hX : ContinuousWithinAt X (Ici t) t)
    (hDl : Tendsto D (𝓝[<] t) (𝓝 (D t)))
    (hDr : Tendsto D (𝓝[>] t) (𝓝 r)) :
    Tendsto (fun n => d (x + X (t+(1-v)*h n) -
      ((1-u)*D (t-v*h n)+u*D (t+(1-v)*h n)))) atTop
      (𝓝 (d (x+X t-((1-u)*D t+u*r)))) := by
  let l (n : ℕ) := t-v*h n
  let a (n : ℕ) := t+(1-v)*h n
  have hl₀ : Tendsto l atTop (𝓝 t) := by
    simpa [l] using (tendsto_const_nhds.sub (hlim.const_mul v) :
      Tendsto (fun n => t-v*h n) atTop (𝓝 (t-v*0)))
  have ha₀ : Tendsto a atTop (𝓝 t) := by
    simpa [a] using (tendsto_const_nhds.add (hlim.const_mul (1-v)) :
      Tendsto (fun n => t+(1-v)*h n) atTop (𝓝 (t+(1-v)*0)))
  have hl₁ : ∀ n, l n ∈ Iio t := fun n =>
    sub_lt_self t (mul_pos hv.1 (hh n))
  have ha₁ : ∀ n, a n ∈ Ioi t := fun n =>
    lt_add_of_pos_right t (mul_pos (sub_pos.mpr hv.2) (hh n))
  have hl : Tendsto l atTop (𝓝[<] t) :=
    tendsto_nhdsWithin_iff.2 ⟨hl₀,Eventually.of_forall hl₁⟩
  have ha : Tendsto a atTop (𝓝[>] t) :=
    tendsto_nhdsWithin_iff.2 ⟨ha₀,Eventually.of_forall ha₁⟩
  have ha' : Tendsto a atTop (𝓝[≥] t) :=
    tendsto_nhdsWithin_iff.2 ⟨ha₀,Eventually.of_forall (fun n => mem_Ici.mpr ((mem_Ioi.mp (ha₁ n)).le))⟩
  have hL := hDl.comp hl
  have hR := hDr.comp ha
  have hXR := hX.tendsto.comp ha'
  exact hd.continuousAt.tendsto.comp
    ((hXR.const_add x).sub ((hL.const_mul (1-u)).add (hR.const_mul u)))
