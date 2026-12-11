-- Prove2me | solution 1 for Mata2024.Bridges.generatorExteriorContinuousFromUnitMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:50.618426+00:00
-- url     : https://prove2.me/submissions/c8c6b2bb-83a4-4175-bbc8-89233db5f722

import Theorems.hex_6e.hex_7b.Thm_Noba2021_Bridges_bvGeneratorUncompensated
import Theorems.hex_f7.hex_a4.Thm_Noba2021_Bridges_bvUncompensatedMarginalChar
import Theorems.hex_d3.hex_1e.Thm_Noba2021_Bridges_bvUncompensatedJumpContinuousGlobal
import Theorems.hex_78.hex_4d.Thm_Mata2024_Bridges_generatorContinuityFromUnitMoment
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Integrable (M.X 1) P)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w d e : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w)
    (hw₁ : Cline1 w d) (hw₂ : ¬ BV M → Cline2 w d e) (a q : ℝ)
    (ha : ¬BV M → 0<a) (hD : ∀ x≥a, d x=1 ∧ e x=0) :
    ContinuousOn (fun x => generator M w d e x-q*w x) (Ici a) := by
  by_cases hv : BV M
  · have hJ := Noba2021.Bridges.bvUncompensatedJumpContinuousGlobal M.ν
      (Noba2021.Bridges.bvUncompensatedMarginalChar M hv hBig).1 w L hw
    let b := M.γ-(∫ z in {z : ℝ | |z|<1}, z ∂M.ν)
    have H : Continuous (fun x => b+(∫ z,w (x+z)-w x ∂M.ν)-q*w x) :=
      (continuous_const.add hJ).sub (hw.continuous.const_mul q)
    exact H.continuousOn.congr (fun x hx => by
      rw [Noba2021.Bridges.bvGeneratorUncompensated M hv hBig w L hw d e x,(hD x hx).1,mul_one])
  · have hJ := (Mata2024.Bridges.generatorContinuityFromUnitMoment P F M hM w d e hw₁ hw₂).2 hv
    have H : ContinuousOn (fun x => M.γ+(∫ z,jumpIntegrand w d x z ∂M.ν)-q*w x) (Ici a) :=
      (continuousOn_const.add (hJ.mono (Ici_subset_Ioi.mpr (ha hv)))).sub (hw.continuous.continuousOn.const_mul q)
    exact H.congr (fun x hx => by simp [generator,(hD x hx).1,(hD x hx).2])
