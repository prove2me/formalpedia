-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.expectedReflectedRecordWeight
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T02:46:44.543693+00:00
-- url     : https://prove2.me/submissions/9e5ff436-dac9-4f7e-8d0c-05424c1d6440

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_51.hex_87.Thm_Renaud2019_Parisian_Bridges_measurableReflectedPathPayoff
import Theorems.hex_fc.hex_13.Thm_Renaud2019_Parisian_Bridges_reflectedRecordWeightFactor
import Theorems.hex_9c.hex_68.Thm_Renaud2019_Parisian_Bridges_progressiveOccupationDiscount
import Theorems.hex_3f.hex_f3.Thm_Renaud2019_Parisian_Bridges_unboundedPassageRewardSplit
import Theorems.hex_80.hex_7f.Thm_Renaud2019_Parisian_Bridges_barrierReserveGeometry
import Theorems.hex_72.hex_da.Thm_AvramDividend_Classical_upperPassage_stopping_rightCont_filtration
import Theorems.hex_99.hex_22.Thm_AvramDividend_Classical_runningSup_eq_rawSup_nonneg
import Theorems.hex_84.hex_8f.Thm_AvramDividend_Classical_runningSup_monotone_and_path_le
import Theorems.hex_8f.hex_7a.Thm_AvramDividend_Classical_runningSup_isDividendStrategy
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (p q b x a h : ℝ) (hxb : x ≤ b) (ha : b-x ≤ a) (hh : 0 ≤ h) :
    let K (z y : ℝ) := ∫⁻ ω,
      let T := firstUp L 0 y ω
      if T < ⊤ then ENNReal.ofReal
        (Real.exp (-q*T.toReal-p*(negativeOccupation
          (riskProcess L z (barrierStrategy L z b)) T.toNNReal ω).toReal))
      else 0 ∂P
    K x (a+h) = K x a * K b h := by
  let T (ω : Ω) := firstUp L 0 a ω
  let U := riskProcess L x (barrierStrategy L x b)
  let d (t : ℝ≥0) (ω : Ω) := ENNReal.ofReal
    (Real.exp (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))
  have ha0 : 0 ≤ a := (sub_nonneg.mpr hxb).trans ha
  have hS : IsStoppingTime 𝓕 (fun ω => (T ω : WithTop ℝ≥0)) := by
    have H := upperPassage_stopping_rightCont_filtration L a
    have hFrc : 𝓕.rightCont = 𝓕 := by
      ext t
      rw [Filtration.rightCont_eq_of_neBot_nhdsGT,hL.2.1 t,iInf_subtype]
      rfl
    rw [hFrc] at H
    have he : T = twoSidedExitUpTime L a := by
      funext ω
      simp only [T,firstUp,if_pos ha0,sub_zero,twoSidedExitUpTimeCorrected,twoSidedExitUpTime]
    rw [he]
    exact H
  have hGeo := Bridges.barrierReserveGeometry L x b hxb
  have hd : IsStronglyProgressive 𝓕 d := Bridges.progressiveOccupationDiscount U hGeo.1 hGeo.2.1 p q
  obtain ⟨G,hGm,hG⟩ := Bridges.measurableReflectedPathPayoff p q b h
  have hPath := Bridges.reflectedRecordWeightFactor L p q b x a h hxb ha hh G hG
  have hLater := Bridges.unboundedPassageRewardSplit L T hS d hd G hGm
  have hRef (ω : Ω) (t : ℝ≥0) :
      riskProcess L b (barrierStrategy L b b) t ω = b+L.X t ω-
        (⨆ u : Icc (0:ℝ≥0) t, L.X u.1 ω) := by
    by_cases ht : t = 0
    · subst t
      rw [←(runningSup_eq_rawSup_nonneg L 0 ω).1]
      simp [riskProcess,barrierStrategy,(runningSup_isDividendStrategy L).1]
    · simp [riskProcess,barrierStrategy,ht,←(runningSup_eq_rawSup_nonneg L t ω).1,
        max_eq_right (runningSup_eq_rawSup_nonneg L t ω).2]
  have hGoalReward (ω : Ω) :
      G (fun u => L.X u ω) = if firstUp L 0 h ω < ⊤ then
        ENNReal.ofReal (Real.exp (-q*(firstUp L 0 h ω).toReal-p*(negativeOccupation
          (riskProcess L b (barrierStrategy L b b)) (firstUp L 0 h ω).toNNReal ω).toReal))
        else 0 := by
    have hBd (t : ℝ≥0) : BddAbove (range (fun v : Icc (0:ℝ≥0) t => L.X v.1 ω)) := by
      refine ⟨runningSup L t ω,?_⟩
      rintro y ⟨s,rfl⟩
      exact ((runningSup_monotone_and_path_le L ω).2 s.1).trans
        ((runningSup_monotone_and_path_le L ω).1 s.2.2)
    have H := hG (fun u => L.X u ω) (L.rightCont ω) hBd
    have he : (⨅ (s : ℝ≥0) (_ : h < L.X s ω), (s:ℝ≥0∞)) = firstUp L 0 h ω := by
      simp [firstUp,twoSidedExitUpTimeCorrected,hh]
    dsimp only at H
    rw [he] at H
    rw [H]
    by_cases hf : firstUp L 0 h ω = ⊤
    · simp [hf]
    · simp only [hf,if_false,if_pos (lt_top_iff_ne_top.mpr hf),
        negativeOccupation, hRef, ENNReal.coe_toNNReal_eq_toReal]
  dsimp only
  calc
    _ = ∫⁻ ω, (if firstUp L 0 (a+h) ω < ⊤ then d (firstUp L 0 (a+h) ω).toNNReal ω else 0) ∂P := by
      simp only [d,U,ENNReal.coe_toNNReal_eq_toReal]
    _ = ∫⁻ ω, (if T ω < ⊤ then d (T ω).toNNReal ω *
        G (fun u => L.X ((T ω).toNNReal + u) ω - L.X (T ω).toNNReal ω) else 0) ∂P :=
      lintegral_congr hPath
    _ = (∫⁻ ω, (if T ω < ⊤ then d (T ω).toNNReal ω else 0) ∂P) *
          (∫⁻ ω, G (fun u => L.X u ω) ∂P) := hLater
    _ = _ := by
      simp_rw [hGoalReward]
      simp only [d,U,T,ENNReal.coe_toNNReal_eq_toReal]
