-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateOccupationHorizonV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:30:22.094704+00:00
-- url     : https://prove2.me/submissions/9299f4ff-ebbd-4d3e-8932-7f129607d22e

import Mathlib
import Theorems.hex_85.hex_7d.Thm_Kyprianou_Ch05_discountedKernelHorizonGenericV1
import Theorems.hex_74.hex_d1.Thm_Kyprianou_Ch05_bivariateCrossingKernelMeasurableV1
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (Pi : Measure (ℝ × ℝ)) [SigmaFinite Pi] (V X : NNReal → Ω → ℝ × ℝ)
    (hV : Measurable (Function.uncurry V)) (hX : ∀ t, Measurable (X t))
    (he : ∀ t : NNReal, 0 < t → V t =ᵐ[Q] X t) (η x : ℝ)
    (T S B A : Set ℝ) (hT : MeasurableSet T) (hS : MeasurableSet S)
    (hB : MeasurableSet B) (hA : MeasurableSet A) :
    let k := fun p : ℝ × ℝ => ∫⁻ z : ℝ × ℝ,
      if z.1 ∈ T ∧ p.1 ∈ S ∧ x-p.2 ∈ B ∧ p.2+z.2-x ∈ A ∧
        p.2 ≤ x ∧ x < p.2+z.2 then (1 : ENNReal) else 0 ∂Pi
    Tendsto (fun n : ℕ => ∫⁻ w, ∫⁻ t in Icc (0 : ℝ) (n : ℝ),
      if 0 < t then ENNReal.ofReal (Real.exp (-η*t))*k (V t.toNNReal w) else 0
        ∂volume ∂Q) atTop
      (nhds (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (Real.exp (-η*t))*
        (∫⁻ p,k p ∂(Q.map (X t.toNNReal))) ∂volume)) := by
  dsimp only
  apply Kyprianou.Ch05.discountedKernelHorizonGenericV1 Q V X hV hX he
  exact Kyprianou.Ch05.bivariateCrossingKernelMeasurableV1 Pi x T S B A hT hS hB hA

