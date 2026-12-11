-- Prove2me | solution 1 for Mata2024.Bridges.normalizedUpperResolventRegular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:11:38.688172+00:00
-- url     : https://prove2.me/submissions/8ca3379b-cf18-4625-989a-99b09577b5bf

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_dd.hex_39.Thm_Mata2024_Bridges_actualFirstMarkCoreEquation
import Theorems.hex_6b.hex_e3.Thm_Mata2024_Bridges_finitePositiveCorePackage
import Theorems.hex_4b.hex_45.Thm_Mata2024_Bridges_zeroPositiveCorePackage
import Theorems.hex_48.hex_a7.Thm_Mata2024_Bridges_coreRewardRegularityInterior
import Theorems.hex_b9.hex_50.Thm_Mata2024_Bridges_upperRewardExactCoreReadback
import Theorems.hex_9b.hex_0f.Thm_Mata2024_Bridges_upperOccupationLeftAtTopUBV
import Theorems.hex_bb.hex_6e.Thm_Mata2024_Bridges_transferDensityAtUpperEndpoint
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open AvramDividend.Classical
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Base M) (hV : ¬BV M) (N : Noba2021.Model P F) (hN : ¬Noba2021.BV N)
    (dual : Bool) (hX : ∀ t w,N.X t w=if dual then -M.X t w else M.X t w)
    (hFin : N.ν (Ioi 0)<⊤) (q b C : ℝ) (hq : 0 < q) (hb : 0 < b) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y,‖f y‖≤C) :
    ∃ d : ℝ→ℝ, DensityOn (Hres M q b f) d (Ioc 0 b) ∧
      ∀ᵐ x ∂volume.restrict (Ioc (0:ℝ) b),ContinuousWithinAt d (Ioc 0 b) x := by
  let e : ℝ := if dual then -1 else 1
  have he : e*e=1 := by cases dual <;> norm_num [e]
  have hs (y : ℝ) : e*y=(if dual then -y else y) := by cases dual <;> simp [e]
  have hCt : ContinuousWithinAt (Hres M q b f) (Iio b) b := by
    change ContinuousWithinAt (fun x => occupation P q (upper M b x) (strictBelow (upper M b x) 0) f)
      (Iio b) b
    simpa only [Bool.false_eq_true,if_false] using
      Mata2024.Bridges.upperOccupationLeftAtTopUBV M hM hV b q C hb hq hC f hf hB false
  by_cases hz : N.ν (Ioi 0)=0
  · obtain ⟨FN,L,hLN,hVar,hRisk⟩ := Mata2024.Bridges.zeroPositiveCorePackage N hN hz
    obtain ⟨G,hmG,hG,hAct⟩ := Mata2024.Bridges.upperRewardExactCoreReadback M q b hb.le f hf
    have hmN (t : ℝ≥0) : Measurable (N.X t) := (N.adapted t).mono (F.le t) le_rfl
    obtain ⟨A,d,hA,hd,hAt,hEq⟩ := Mata2024.Bridges.coreRewardRegularityInterior P N.X hmN FN L hRisk
      hLN hVar b q C hb hq hC f hf hB dual G hmG hG
    have HA : EqOn (Hres M q b f) A (Ioo 0 b) := by
      intro x hx
      rw [hAct x,hEq x hx]
      apply integral_congr_ae
      apply Eventually.of_forall
      intro w
      apply congrArg (fun p : ℝ≥0→ℝ => G (x,p))
      funext t
      rw [hX]
      cases dual <;> simp
    exact ⟨d,Mata2024.Bridges.transferDensityAtUpperEndpoint (Hres M q b f) A d b hb HA hCt hAt hA hd⟩
  · let r := (N.ν (Ioi 0)).toReal
    have hp : 0<N.ν (Ioi 0) := bot_lt_iff_ne_bot.mpr hz
    have hr : 0<r := ENNReal.toReal_pos hz hFin.ne
    obtain ⟨Λ,Ξ,mΛ,mΞ,Q,R,Y,J,FQ,L,T,A,μ,hQ,hR,hμ,hYm,hJm,hLN,hVar,hRisk,hLaw,hT,hA,hM',hCore,hMark⟩ :=
      Mata2024.Bridges.finitePositiveCorePackage N hN hFin hp
    letI : MeasurableSpace Λ := mΛ
    letI : MeasurableSpace Ξ := mΞ
    letI : IsProbabilityMeasure Q := hQ
    letI : IsProbabilityMeasure R := hR
    letI : IsProbabilityMeasure μ := hμ
    have HLaw : P.map (fun w t => e*M.X t w) =
        (Q.prod R).map (fun (p : Λ×Ξ) t => Y t p.1+J t p.2) := by
      convert hLaw using 2
      funext w t
      rw [hs,hX]
    have hYm' : Measurable (fun w t => Y t w) := measurable_pi_lambda _ hYm
    have hJm' : Measurable (fun w t => J t w) := measurable_pi_lambda _ hJm
    obtain ⟨hmG,hBg,G,hmG0,hG,hAct⟩ := Mata2024.Bridges.actualFirstMarkCoreEquation M Q R μ e r he hr
      (fun w t => Y t w) (fun w t => J t w) T A hYm' hJm' HLaw hT hA hM' hCore hMark q b C hq hb hC f hf hB
    let g (y : ℝ) := f y+r*(∫ z,Hres M q b f (min b (y+e*z)) ∂μ)
    obtain ⟨V,d,hDen,hd,hTop,hEq⟩ := Mata2024.Bridges.coreRewardRegularityInterior Q Y hYm FQ L hRisk
      hLN hVar b (q+r) (C+r*(C/q)) hb (add_pos hq hr) (by positivity)
      g hmG hBg dual G hmG0 hG
    have HV : EqOn (Hres M q b f) V (Ioo 0 b) := by
      intro x hx
      rw [hAct x ⟨hx.1.le,hx.2.le⟩,hEq x hx]
      apply integral_congr_ae
      exact Eventually.of_forall fun w => by simp only [hs]
    exact ⟨d,Mata2024.Bridges.transferDensityAtUpperEndpoint (Hres M q b f) V d b hb HV hCt hTop hDen hd⟩
