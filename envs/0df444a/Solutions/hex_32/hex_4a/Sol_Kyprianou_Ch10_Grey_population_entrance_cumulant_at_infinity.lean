-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.population_entrance_cumulant_at_infinity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:47:54.459471+00:00
-- url     : https://prove2.me/submissions/c1f7ec19-1f3b-4191-bbac-c6c51c0c51f4

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_e2.hex_29.Thm_Kyprianou_Ch10_Grey_grey_actual_extinction_probability_formula
import Theorems.hex_af.hex_72.Thm_Kyprianou_Ch10_Grey_actual_finite_extinction_equals_integer_zero_supremum
import Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
import Theorems.hex_ca.hex_ac.Thm_Kyprianou_Ch10_Grey_survival_to_fixed_time_is_positive_population
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity extinction extinctionProbability)
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y) (hY : HasIdentifiedMechanism Y T)
    (hk : T.killing = 0) (hg : MechanismGrows T) (hGrey : GreyAtInfinity T)
    (ρ : ℝ) (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ) :
    let p := fun t : Time => Y.law 1 {w | Y.process t w = 0}
    let v := fun t : Time => Real.toNNReal (-Real.log ((p t).toReal))
    Tendsto v atTop (nhdsWithin (0 : Time) (Ioi 0)) ∧ ∀ᶠ t in atTop, 0 < p t := by
  let P := Y.law 1
  letI : IsProbabilityMeasure P := Y.probability 1
  let p := fun t : Time => P {w | Y.process t w = 0}
  let v := fun t : Time => Real.toNNReal (-Real.log ((p t).toReal))
  have hnot : ¬ SupercriticalMechanism (Mechanism.psi T) := by
    rintro ⟨s,hs,hneg⟩
    have he : s = (ρ : EReal) := tendsto_nhds_unique hs hρ
    rw [he] at hneg
    exact hneg.not_ge (EReal.coe_nonneg.mpr hn)
  have hroot : Progeny.rightmostRoot (Mechanism.psi T) = 0 :=
    le_antisymm (not_lt.mp fun h => hnot ((positive_root_iff_supercritical T hk hg).mp h)) zero_le
  have hext : extinctionProbability Y 1 = 1 := by
    rw [grey_actual_extinction_probability_formula Y T hM hCd hY hk hg hGrey 1,hroot]
    simp [Immigration.expNegExtended]
  have hsup : (⨆ n : ℕ, p ((n : Time)+1)) = 1 := by
    rw [← actual_finite_extinction_equals_integer_zero_supremum Y T hM hCd hY 1]
    exact hext
  have hp (t : Time) (ht : 0 < t) : p t = P {w | extinction Y w ≤ (t : Mass)} := by
    apply measure_congr
    filter_upwards [survival_to_fixed_time_is_positive_population Y T hM hCd hY 1 t ht] with w h
    apply propext
    change Y.process t w = 0 ↔ extinction Y w ≤ (t : Mass)
    simpa only [not_lt,not_ne_iff] using (not_congr h).symm
  have hmono (r s : Time) (hr : 0 < r) (hrs : r ≤ s) : p r ≤ p s := by
    rw [hp r hr,hp s (hr.trans_le hrs)]
    exact measure_mono (fun w hw => hw.trans (ENNReal.coe_le_coe.mpr hrs))
  have hlim : Tendsto p atTop (nhds (1 : Mass)) := by
    refine tendsto_order.2 ⟨?_,?_⟩
    · intro a ha
      have H : a < ⨆ n : ℕ, p ((n : Time)+1) := by rw [hsup]; exact ha
      obtain ⟨n,hn⟩ := lt_iSup_iff.mp H
      filter_upwards [eventually_ge_atTop ((n : Time)+1)] with t ht
      exact hn.trans_le (hmono _ _ (by positivity) ht)
    · intro a ha
      exact Eventually.of_forall fun t => (show p t ≤ 1 from prob_le_one).trans_lt ha
  have hlt (t : Time) : p t < 1 := by
    apply lt_of_le_of_ne (show p t ≤ 1 from prob_le_one)
    intro he
    have hh : ∀ᵐ w ∂P, Y.process t w = 0 := by
      apply (prob_compl_eq_zero_iff (measurableSet_eq_fun (Y.measurable_coordinate t) measurable_const)).mpr
      exact he
    have hm := (actual_population_first_moment Y T hY hk ρ hρ hn 1 t zero_lt_one).2
    change (∫ w, (Y.process t w).toReal ∂P) = ((1 : Time) : ℝ) * _ at hm
    have hz : (∫ w, (Y.process t w).toReal ∂P) = 0 := by
      rw [← integral_zero Ω ℝ]
      apply integral_congr_ae
      filter_upwards [hh] with w hw
      simp [hw]
    rw [hz] at hm
    exact (Real.exp_pos (-ρ * (t : ℝ))).ne' (by simpa using hm.symm)
  have hpos : ∀ᶠ t : Time in atTop, 0 < p t := hlim.eventually (Ioi_mem_nhds zero_lt_one)
  have hV0 : Tendsto v atTop (nhds 0) := by
    have ht := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hlim
    have H := (Real.continuousAt_log (x := (1 : ℝ)) one_ne_zero).tendsto
    have ht' : Tendsto (fun t => (p t).toReal) atTop (nhds (1 : ℝ))  := by simpa only [Function.comp_def,ENNReal.toReal_one] using ht
    simpa [v,Function.comp_def] using continuous_real_toNNReal.continuousAt.tendsto.comp (H.comp ht').neg
  have hVp : ∀ᶠ t in atTop, v t ∈ Ioi (0 : Time) := by
    filter_upwards [hpos] with t ht
    have hfin : p t ≠ ⊤ := measure_ne_top P _
    have h1 : 0 < (p t).toReal := ENNReal.toReal_pos ht.ne' hfin
    have h2 : (p t).toReal < 1 := by
      simpa using ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top |>.mpr (hlt t)
    exact Real.toNNReal_pos.mpr (neg_pos.mpr (Real.log_neg h1 h2))
  exact ⟨tendsto_nhdsWithin_iff.mpr ⟨hV0,hVp⟩,hpos⟩
