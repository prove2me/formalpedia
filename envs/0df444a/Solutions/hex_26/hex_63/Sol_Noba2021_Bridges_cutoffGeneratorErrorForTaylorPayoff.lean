-- Prove2me | solution 1 for Noba2021.Bridges.cutoffGeneratorErrorForTaylorPayoff
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:18:41.75081+00:00
-- url     : https://prove2.me/submissions/48b5d4d4-648b-4a19-9c25-69b6427e336f

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_89.hex_82.Thm_Noba2021_Bridges_generatorCutoffSplit
import Theorems.hex_00.hex_bc.Thm_Noba2021_Bridges_restrictedLevyMeasureCutoff
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (w d e : ℝ → ℝ) (hw : Measurable w) (C : ℝ) (hC : 0 ≤ C)
    (hT : ∀ x z, |w (x+z)-w x-d x*z|≤C*z^2)
    (η : ℝ) (hη : 0<η) (hη₁ : η≤1) (x : ℝ)
    (hI : Integrable (jumpIntegrand w d x) M.ν) :
    let b := M.γ-(∫ z in {z : ℝ | η≤|z|}, (if |z|<1 then z else 0) ∂M.ν)
    let G := b*d x+(M.σ2:ℝ)/2*e x+
      ∫ z in {z : ℝ | η≤|z|}, w (x+z)-w x ∂M.ν
    |G-generator M w d e x|≤C*(∫ z in {z : ℝ | |z|<η}, z^2 ∂M.ν) := by
  dsimp only
  let S := {z : ℝ | |z|<η}
  let A := {z : ℝ | η≤|z|}
  let g (z : ℝ) := w (x+z)-w x-d x*z
  let v := ∫ z in A, (if |z|<1 then z else 0) ∂M.ν
  let I := ∫ z in A, w (x+z)-w x ∂M.ν
  let G := (M.γ-v)*d x+(M.σ2:ℝ)/2*e x+I
  have hν : IsLevyMeasure M.ν := ⟨M.triplet.1,M.triplet.2.1⟩
  have h := Noba2021.Bridges.generatorCutoffSplit M.ν hν w d x η hη hη₁ hI
  change (∫ z, jumpIntegrand w d x z ∂M.ν) = (∫ z in S,g z ∂M.ν)+I-d x*v at h
  have he : G-generator M w d e x = -(∫ z in S, g z ∂M.ν) := by
    unfold G generator
    rw [h]
    ring
  have hS := (Noba2021.Bridges.restrictedLevyMeasureCutoff M.ν hν η hη₁).2.2
  have hB := norm_integral_le_of_norm_le (f:=g) (hS.const_mul C)
    (Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs,g] using hT x z))
  change |G-generator M w d e x|≤_
  rw [he,abs_neg]
  rwa [Real.norm_eq_abs,integral_const_mul] at hB
