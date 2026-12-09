-- Prove2me | solution 1 for Noba2021.Bridges.actualPositiveFirstMarkRenewal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T21:42:14.140528+00:00
-- url     : https://prove2.me/submissions/58faf9c3-1087-48b9-a56d-618e99fe97b8

import Theorems.hex_d6.hex_3f.Thm_Noba2021_Bridges_exponentialArrivalIsDiffuse
import Theorems.hex_c9.hex_ef.Thm_Noba2021_Bridges_stoppedFirstMarkCoordinateRenewal
import Theorems.hex_78.hex_d1.Thm_Noba2021_Bridges_firstMarkCoordinateExpectationOnProduct
import Theorems.hex_a8.hex_a3.Thm_Noba2021_Bridges_finitePositiveMarkPaths
import Theorems.hex_d3.hex_b6.Thm_Noba2021_Bridges_rawCoreExitClockCharts
import Theorems.hex_9e.hex_60.Thm_Noba2021_Bridges_independentFirstMarkRenewalIntegrals
import Theorems.hex_3b.hex_fe.Thm_Noba2021_Bridges_classicalCoreHeadFromOriginalPaths
import Theorems.hex_ec.hex_54.Thm_Noba2021_Bridges_classicalCoreMarkedKilledIntegral
import Theorems.hex_b2.hex_32.Thm_Noba2021_Bridges_measurableCadlagPathEvaluation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω Λ Ξ : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Λ] [MeasurableSpace Ξ]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (Q : Measure Λ) [IsProbabilityMeasure Q] (R : Measure Ξ) [IsProbabilityMeasure R]
    (Y : ℝ≥0 → Λ → ℝ) (J : ℝ≥0 → Ξ → ℝ)
    (hY : IsLevyProcess Y Q) (hJ : IsLevyProcess J R)
    (hYm : ∀ t,Measurable (Y t)) (hJm : ∀ t,Measurable (J t))
    (hLaw : P.map (fun ω t => M.X t ω)=(Q.prod R).map (fun p : Λ×Ξ => fun t => Y t p.1+J t p.2))
    (T L : Ξ → ℝ) (hTm : AEMeasurable T R) (hLm : AEMeasurable L R)
    (q a r x : ℝ) (hq : 0 < q) (hr : 0 < r)
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hMarks : R.map (fun w => (T w,L w))=(expMeasure r).prod μ)
    (hM : ∀ᵐ w ∂ R, let s := (T w).toNNReal
      0 < T w ∧ L w=J s w ∧ 0 < L w ∧ (∀ t < s,J t w=0))
    (FQ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Λ Q)))
    (N : SpectrallyNegativeLevy Q.completion FQ) [IsProbabilityMeasure Q.completion]
    (hN : ∀ᵐ w ∂Q.completion, ∀ t,N.X t w=Y t w)
    (W : ℝ → ℝ) (hW : Continuous W) (κ : Measure ℝ)
    (hRes : IsIntervalKilledResolvent Q.completion (shifted N.X x) (q+r) a κ)
    (hDen : κ=(volume.restrict (Icc 0 a)).withDensity
      (fun y => ENNReal.ofReal (killedIntervalDensity W a x y)))
    (hK : ∀ y∈Ioo 0 a,0 ≤ killedIntervalDensity W a x y)
    (i : Bool) (p : ℝ → ℝ) (hp : Measurable p) (hpb : ∀ z,p z∈Icc (0:ℝ) 1)
    (he : p = if i then phiUp M q a else phiDown M q a) :
    let U := firstAbove (shifted N.X x) a
    let D := firstBelow (shifted N.X x) 0
    p x = (∫ w, if i then (if U w < D w then disc (q+r) (U w) else 0)
          else (if D w < U w then disc (q+r) (D w) else 0) ∂Q.completion)+
      r*(∫ y in Ioo (0:ℝ) a,killedIntervalDensity W a x y*(∫ z,p (y+z) ∂μ) ∂volume) := by
  letI : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  letI : NullSingletonClass (expMeasure r) := Noba2021.Bridges.exponentialArrivalIsDiffuse r
  let A (w : Λ) (t : ℝ≥0) := Y t w
  let B (w : Ξ) (t : ℝ≥0) := J t w
  have hAm : Measurable A := measurable_pi_lambda _ hYm
  have hPaths := Noba2021.Bridges.finitePositiveMarkPaths Q R (expMeasure r) μ A B T L
    hAm hY hJ hTm hLm hMarks hM FQ N hN
  obtain ⟨G,_,hG,V,hV,hValue,hC⟩ :=
    Noba2021.Bridges.stoppedFirstMarkCoordinateRenewal M q a x hq i p hp hpb he
  obtain ⟨U,D,hU,hD,hUD⟩ := Noba2021.Bridges.rawCoreExitClockCharts a x
  let u (w : Λ) := U (A w)
  let d (w : Λ) := D (A w)
  have heUD : ∀ᵐ w ∂Q, u w=firstAbove (fun t (_ : Unit) => x+A w t) a () ∧
      d w=firstBelow (fun t (_ : Unit) => x+A w t) 0 () :=
    hY.cadlag_ae.mono (fun w hw => hUD (A w) (fun t => (hw t).1))
  have hum : Measurable u := hU.comp hAm
  have hdm : Measurable d := hD.comp hAm
  obtain ⟨E,hEm,hE⟩ := Noba2021.Bridges.measurableCadlagPathEvaluation
  have hM₀ : Measurable (fun ω t => M.X t ω) :=
    measurable_pi_lambda _ (fun t => (M.adapted t).mono (F.le t) le_rfl)
  have hAB : Measurable (fun w : Λ×Ξ => fun t => Y t w.1+J t w.2) :=
    measurable_pi_lambda _ (fun t => ((hYm t).comp measurable_fst).add ((hJm t).comp measurable_snd))
  have hValue' : p x=(∫ w : Λ×Ξ,V (fun t => Y t w.1+J t w.2) ∂Q.prod R) := by
    rw [hValue,← integral_map hM₀.aemeasurable hV.aestronglyMeasurable,hLaw,
      integral_map hAB.aemeasurable hV.aestronglyMeasurable]
  have hProd := Noba2021.Bridges.firstMarkCoordinateExpectationOnProduct Q R (expMeasure r) μ A B T L
    hAm hTm hLm hMarks hPaths q a x hq i p hp G hG V hC u d hum hdm heUD E hEm hE
  let S (w : Λ) : Set ℝ := {t | (t.toNNReal:WithTop ℝ≥0) < min (u w) (d w)}
  let H (w : Λ) (t z : ℝ) := p (x+E (A w,t.toNNReal)+z)
  have hId : Measurable (fun z : WithTop ℝ≥0 => (z:ℝ≥0∞)) := by
    have hc : Continuous (fun z : WithTop ℝ≥0 => (z:ℝ≥0∞)) := continuous_id
    exact hc.measurable
  have hSm (w : Λ) : MeasurableSet (S w) :=
    measurableSet_lt (α:=ℝ≥0∞) (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) (measurable_const (a:=(min (u w) (d w):ℝ≥0∞)))
  have hHm : Measurable (fun w : Λ×(ℝ×ℝ) =>
      (S w.1 ∩ Ici 0).indicator (fun t => Real.exp (-q*t)*H w.1 t w.2.2) w.2.1) := by
    have ht : Measurable (fun w : Λ×(ℝ×ℝ) => w.2.1) := measurable_fst.comp measurable_snd
    have he := hEm.comp ((hAm.comp measurable_fst).prodMk ht.real_toNNReal)
    apply Measurable.ite
    · exact (measurableSet_lt
        (measurable_coe_nnreal_ennreal.comp ht.real_toNNReal) (hId.comp ((hum.min hdm).comp measurable_fst))).inter
        (measurableSet_le measurable_const ht)
    · exact ((measurable_const.mul ht).exp).mul (hp.comp
        ((measurable_const.add he).add (measurable_snd.comp measurable_snd)))
    · exact measurable_const
  have hOcc := Noba2021.Bridges.classicalCoreMarkedKilledIntegral Q A FQ N hN μ a (q+r) x
    (add_pos hq hr) W hW κ hRes hDen hK u d heUD E hEm hE hAm hum hdm p hp hpb
  have hHead := Noba2021.Bridges.classicalCoreHeadFromOriginalPaths Q A FQ N hN a (q+r) x
    (add_pos hq hr) u d heUD hum hdm i
  rw [hValue',hProd]
  dsimp only at hHead hOcc ⊢
  cases i
  · have hJ' := Noba2021.Bridges.independentFirstMarkRenewalIntegrals Q μ q r hq hr d u hdm hum
      S hSm H (fun _ _ _ => hpb _) hHm
    have hRew := hJ'.trans (congrArg₂ (·+·) hHead (congrArg (r*·) hOcc))
    refine Eq.trans ?_ hRew
    apply integral_congr_ae
    refine Eventually.of_forall (fun z => ?_)
    simp only [Bool.false_eq_true,if_false,S,H,Set.indicator,mem_inter_iff,mem_setOf_eq,mem_Ici,and_comm]
  · have hJ' := Noba2021.Bridges.independentFirstMarkRenewalIntegrals Q μ q r hq hr u d hum hdm
      S hSm H (fun _ _ _ => hpb _) hHm
    have hRew := hJ'.trans (congrArg₂ (·+·) hHead (congrArg (r*·) hOcc))
    refine Eq.trans ?_ hRew
    apply integral_congr_ae
    refine Eventually.of_forall (fun z => ?_)
    simp only [if_true,S,H,Set.indicator,mem_inter_iff,mem_setOf_eq,mem_Ici,and_comm]
