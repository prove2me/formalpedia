-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.killedClockMeasurableSupport
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:45:42.806277+00:00
-- url     : https://prove2.me/submissions/0243fe89-a196-409d-b32d-2355f8058e27

import Theorems.hex_e0.hex_1a.Thm_Kyprianou_Ch08_StageB_strict_passage_extended_clocks_measurable
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_aa.hex_49.Thm_Noba2018_Periodic_Bridges_killedSurvivalGeometry
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) :
    let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
    let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
    let M (r y : ℝ) := (P.prod (expMeasure r)).withDensity
      ({w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}.indicator
        (fun w : Ω × ℝ => ENNReal.ofReal (Real.exp (-q*w.2))))
    Measurable X ∧ (∀ y, Measurable (τ y)) ∧
      ∀ r y : ℝ, 0 ≤ y → ∀ᵐ w ∂M r y, -y ≤ X w := by
  let τ (y : ℝ) (w : Ω) : ℝ≥0∞ := tauMinus (shifted L.X y) 0 w
  let X (w : Ω × ℝ) := L.X w.2.toNNReal w.1
  let D (w : Ω × ℝ) := ENNReal.ofReal (Real.exp (-q*w.2))
  have hXj := rightContinuous_measurable_sections_joint_evaluation L.X
    (fun t => (L.adapted t).mono (𝓕.le t) le_rfl) L.rightCont
  have hX : Measurable X := hXj.comp (measurable_snd.real_toNNReal.prodMk measurable_fst)
  have hT (y : ℝ) : Measurable (τ y) := by
    let trace (w : Ω) : ℝ≥0 → ℝ := fun t => L.X t w
    let S := Set.range trace
    let κ (w : Ω) : S := ⟨trace w,⟨w,rfl⟩⟩
    let Z (t : ℝ≥0) (w : S) : ℝ := y+w.val t
    have hm (t : ℝ≥0) : Measurable (L.X t) := (L.adapted t).mono (𝓕.le t) le_rfl
    have htrace : Measurable trace := measurable_pi_lambda _ hm
    have hκ : Measurable κ := htrace.subtype_mk
    have hZm (t : ℝ≥0) : Measurable (Z t) :=
      measurable_const.add ((measurable_pi_apply t).comp measurable_subtype_coe)
    have hZR (w : S) (t : ℝ≥0) : ContinuousWithinAt (fun s => Z s w) (Ici t) t := by
      obtain ⟨v,hv⟩ := w.property
      change ContinuousWithinAt (fun s => y+w.val s) (Ici t) t
      rw [← hv]
      exact continuousWithinAt_const.add (L.rightCont v t)
    exact (strict_passage_extended_clocks_measurable Z 0 hZm hZR).2.comp hκ
  refine ⟨hX,hT,?_⟩
  intro r y hy
  let E := {w : Ω × ℝ | ENNReal.ofReal w.2 < τ y w.1}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_snd.ennreal_ofReal ((hT y).comp measurable_fst)
  have hD : Measurable D := ((measurable_const.mul measurable_snd).exp).ennreal_ofReal
  change ∀ᵐ w ∂((P.prod (expMeasure r)).withDensity (E.indicator D)), -y ≤ X w
  apply (ae_withDensity_iff (hD.indicator hE)).mpr
  refine Eventually.of_forall (fun w hw => ?_)
  have hz : w ∈ E := by
    by_contra! h
    exact hw (indicator_of_notMem h _)
  have H := (Noba2018.Periodic.Bridges.killedSurvivalGeometry L).2.2 w.1 y hy w.2.toNNReal hz
  change -y ≤ L.X w.2.toNNReal w.1
  linarith
