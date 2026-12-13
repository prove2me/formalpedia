-- Prove2me | solution 1 for RefractedLevy2010.Bridges.occupationRewardByDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:40:46.444586+00:00
-- url     : https://prove2.me/submissions/a30c7d6b-7c50-45dc-8f4f-81f8d82b91e5

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_ff.hex_36.Thm_RefractedLevy2010_Bridges_occupationTimeFirst

open MeasureTheory Set Filter RefractedLevy2010 Kyprianou.Ch08
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [SFinite P]
    (U : ℝ≥0 → Ω → ℝ) (hU : Measurable (Function.uncurry U))
    (q : ℝ) (T : Ω → ℝ≥0∞) (hT : Measurable T)
    (f : ℝ → ℝ) (hf : HasDensity P U q T f)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ t : ℝ≥0, ∫⁻ ω, if (t : ℝ≥0∞) < T ω then
      ENNReal.ofReal (Real.exp (-q*(t : ℝ))) * g (U t ω) else 0 ∂P ∂positiveTimeLebesgue) =
      ∫⁻ y, ENNReal.ofReal (f y) * g y := by
  classical
  let μ := positiveTimeLebesgue
  haveI : SFinite μ := by
    unfold μ positiveTimeLebesgue
    infer_instance
  let D (z : ℝ≥0 × Ω) : ℝ≥0∞ :=
    if (z.1 : ℝ≥0∞) < T z.2 then ENNReal.ofReal (Real.exp (-q*(z.1 : ℝ))) else 0
  have hD : Measurable D :=
    ((measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst)).exp.ennreal_ofReal).ite
      (measurableSet_lt (ENNReal.continuous_coe.measurable.comp measurable_fst) (hT.comp measurable_snd))
      measurable_const
  let M := (μ.prod P).withDensity D
  let N := volume.withDensity (fun y => ENNReal.ofReal (f y))
  have hMap : M.map (Function.uncurry U) = N := by
    ext B hB
    rw [Measure.map_apply hU hB,show M ((Function.uncurry U) ⁻¹' B) =
      ∫⁻ z in (Function.uncurry U) ⁻¹' B, D z ∂(μ.prod P) from withDensity_apply D (hU hB),
      show N B = ∫⁻ y in B, ENNReal.ofReal (f y) from withDensity_apply _ hB,
      ← hf.2.2 B hB,
      RefractedLevy2010.Bridges.occupationTimeFirst P U hU q T hT B hB,
      ← lintegral_indicator (hU hB)]
    let K : ℝ≥0 × Ω → ℝ≥0∞ := ((Function.uncurry U) ⁻¹' B).indicator D
    have hK : Measurable K := hD.indicator (hU hB)
    change ∫⁻ z, K z ∂(μ.prod P) = _
    rw [lintegral_prod _ hK.aemeasurable]
    apply lintegral_congr
    intro t
    let C : Set Ω := {ω | (t : ℝ≥0∞) < T ω ∧ U t ω ∈ B}
    have hC : MeasurableSet C :=
      (measurableSet_lt measurable_const hT).inter
        (hB.preimage (hU.comp (measurable_const.prodMk measurable_id)))
    have hCtr : (fun ω => K (t,ω)) = C.indicator (fun _ => ENNReal.ofReal (Real.exp (-q*(t : ℝ)))) := by
      funext ω
      by_cases h₁ : U t ω ∈ B <;> by_cases h₂ : (t : ℝ≥0∞) < T ω <;>
        simp [K,D,C,Function.uncurry,h₁,h₂]
    rw [hCtr,lintegral_indicator hC,lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  have H := congrArg (fun M : Measure ℝ => ∫⁻ y, g y ∂M) hMap
  change (∫⁻ y, g y ∂M.map (Function.uncurry U)) = ∫⁻ y, g y ∂N at H
  rw [lintegral_map hg hU,show (∫⁻ y, g y ∂N) =
      ∫⁻ y, ENNReal.ofReal (f y) * g y from lintegral_withDensity_eq_lintegral_mul _ hf.1.ennreal_ofReal hg] at H
  have hW : (∫⁻ z, g (Function.uncurry U z) ∂M) = ∫⁻ z, D z * g (Function.uncurry U z) ∂(μ.prod P) :=
    lintegral_withDensity_eq_lintegral_mul _ hD (hg.comp hU)
  rw [hW] at H
  have hProd : Measurable (fun z : ℝ≥0 × Ω => D z * g (Function.uncurry U z)) := hD.mul (hg.comp hU)
  rw [lintegral_prod _ hProd.aemeasurable] at H
  rw [← H]
  apply lintegral_congr
  intro t
  apply lintegral_congr
  intro ω
  by_cases h : (t : ℝ≥0∞) < T ω <;> simp [D,Function.uncurry,h]
