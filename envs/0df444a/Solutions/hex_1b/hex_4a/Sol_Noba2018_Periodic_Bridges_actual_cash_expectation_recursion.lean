-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.actual_cash_expectation_recursion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:24:48.123766+00:00
-- url     : https://prove2.me/submissions/be6dd24a-99d7-4ff4-8555-8ebc555c7c59

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
import Theorems.hex_64.hex_f6.Thm_Noba2018_Periodic_Bridges_joint_restart_at_observation
import Theorems.hex_9e.hex_76.Thm_Noba2018_Periodic_Bridges_path_barrier_earned_measurable
import Theorems.hex_0a.hex_a4.Thm_Noba2018_Periodic_Bridges_cash_expectation_recursion
import Theorems.hex_69.hex_9d.Thm_Noba2018_Periodic_count_path_geometry
import Theorems.hex_6e.hex_e9.Thm_Noba2018_Periodic_observation_stopped_history
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal Topology _root_.Classical
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open scoped ENNReal _root_.Classical

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (q r x b : ℝ)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (hStop : ∀ n t, MeasurableSet[𝓕 t] {w | T n w ≤ t})
    (hRuin : IsStoppingTime 𝓕 (ruinTime L x (fun _ _ => 0)))
    (K : Measure ℝ)
    (hK : ∀ A : Set ℝ, MeasurableSet A → K A =
      ∫⁻ w, if (T 0 w : ℝ≥0∞) ≤ ruinTime L x (fun _ _ => 0) w ∧
        x+L.X (T 0 w) w ∈ A then ENNReal.ofReal (Real.exp (-q*(T 0 w : ℝ))) else 0 ∂P) :
    let E := fun n z => ∫⁻ w, pathBarrierEarned (fun t => L.X t w) (fun j => T j w) q z b n ∂P
    (∀ n z, Measurable (fun w => pathBarrierEarned (fun t => L.X t w) (fun j => T j w) q z b n)) ∧
    (∀ n, Measurable (E n)) ∧
    E 0 x = ∫⁻ y, ENNReal.ofReal (max 0 (y-b)) ∂K ∧
    (∀ n, E (n+1) x = ∫⁻ y, E n (min b y) ∂K) := by
  let Hist := ℝ≥0 × ℝ × Bool
  let Fut := (ℝ≥0 → ℝ) × (ℕ → ℝ≥0)
  have hHistoryProduct
      (P : Measure Ω) [IsFiniteMeasure P] (ν : Measure Fut) [IsFiniteMeasure ν]
      (h : Ω → Hist) (Y : Ω → Fut) (hh : Measurable h) (hmY : Measurable Y)
      (hRegen : ∀ B : Set Hist, MeasurableSet B →
        (P.restrict (h ⁻¹' B)).map Y = P (h ⁻¹' B) • ν) :
      P.map (fun w => (h w,Y w)) = (P.map h).prod ν := by
    letI : IsFiniteMeasure (P.map h) := Measure.isFiniteMeasure_map _ _
    letI : IsFiniteMeasure (P.map (fun w => (h w,Y w))) := Measure.isFiniteMeasure_map _ _
    apply Measure.ext_prod
    intro B C hB hC
    rw [Measure.map_apply (hh.prodMk hmY) (hB.prod hC),Measure.prod_prod,
      Measure.map_apply hh hB]
    change P (h ⁻¹' B ∩ Y ⁻¹' C) = _
    have H := congrArg (fun Q : Measure Fut => Q C) (hRegen B hB)
    rw [Measure.map_apply hmY hC, Measure.restrict_apply (hmY hC),
      Measure.smul_apply, smul_eq_mul] at H
    rwa [inter_comm]
  have hWeighted
      (P : Measure Ω) (K : Measure ℝ) (Y : Ω → ℝ) (hmY : Measurable Y)
      (w : Ω → ℝ≥0∞) (hmw : Measurable w)
      (hK : ∀ A : Set ℝ, MeasurableSet A → K A = ∫⁻ ω, if Y ω ∈ A then w ω else 0 ∂P) :
      ∀ f : ℝ → ℝ≥0∞, Measurable f → (∫⁻ y, f y ∂K) = ∫⁻ ω, w ω*f (Y ω) ∂P := by
    have H : K = (P.withDensity w).map Y := by
      ext1 A hA
      rw [hK A hA,Measure.map_apply hmY hA,withDensity_apply _ (hmY hA),
        ← lintegral_indicator (hmY hA)]
      congr 1
    intro f hf
    rw [H,lintegral_map hf hmY]
    have hmf : Measurable (fun ω => f (Y ω)) := hf.comp hmY
    exact lintegral_withDensity_eq_lintegral_mul _ hmw hmf
  letI : IsProbabilityMeasure P := L.isProbability
  let τ := ruinTime L x (fun _ _ => 0)
  let S := T 0
  let H (w : Ω) : ℝ≥0 × ℝ × Bool :=
    (S w,x+L.X (S w) w,if (S w : ℝ≥0∞) ≤ τ w then true else false)
  let p (w : Ω) := ((fun t => L.X t w),(fun n => T n w))
  let Y (w : Ω) := ((fun t => L.X (S w+t) w-L.X (S w) w),(fun n => T (n+1) w-S w))
  let ν := P.map p
  have ht (w : Ω) : StrictMono (fun j => T j w) := (hT.2.2.1 w).2.1
  have hd (w : Ω) : Tendsto (fun j => T j w) atTop atTop := (hT.2.2.1 w).2.2
  have hc w := count_path_geometry T w (ht w) (hd w)
  have hc₁ (w : Ω) (n : ℕ) (t : ℝ≥0) : T n w ≤ t ↔ n < count T t w := (hc w).1 n t
  have hc₂ (w : Ω) (t : ℝ≥0) :
      (fun s => count T s w) =ᶠ[𝓝[Ici t] t] (fun _ => count T t w) := (hc w).2 t
  have hs : IsStoppingTime 𝓕 (fun w => (S w : ℝ≥0∞)) := by
    intro t
    change MeasurableSet[𝓕 t] {w | (S w : ℝ≥0∞) ≤ (t : ℝ≥0∞)}
    simpa only [S,ENNReal.coe_le_coe] using hStop 0 t
  have hH : Measurable[hs.measurableSpace] H :=
    observation_stopped_history L T hStop 0 x τ hRuin hs
  have hmH : Measurable H := hH.mono hs.measurableSpace_le le_rfl
  have hmX (t : ℝ≥0) : Measurable (L.X t) := (L.adapted t).mono (𝓕.le t) le_rfl
  have hXj := rightContinuous_measurable_sections_joint_evaluation L.X hmX (fun w t => L.rightCont w t)
  have hp : Measurable p :=
    (measurable_pi_lambda _ hmX).prodMk (measurable_pi_lambda _ hT.2.1)
  letI : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have hmS : Measurable S := hT.2.1 0
  have hmY : Measurable Y := (measurable_pi_lambda _ fun t =>
    (hXj.comp ((hmS.add_const t).prodMk measurable_id)).sub
      (hXj.comp (hmS.prodMk measurable_id))).prodMk
    (measurable_pi_lambda _ fun j => (hT.2.1 (j+1)).sub hmS)
  have hP : P.map (fun w => (H w,Y w)) = (P.map H).prod ν := by
    apply hHistoryProduct P ν H Y hmH hmY
    intro B hB
    have hEv : ∀ t : ℝ≥0, MeasurableSet[𝓕 t] (H ⁻¹' B ∩ {w | T 0 w ≤ t}) := by
      intro t
      have H' := (hs.measurableSet _).mp (hH hB)
      have HH := H'.2 t
      change MeasurableSet[𝓕 t] (H ⁻¹' B ∩
        {w | (S w : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}) at HH
      have heq : {w | (S w : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
          {w | T 0 w ≤ t} := Set.ext fun w => WithTop.coe_le_coe
      rw [heq] at HH
      exact HH
    have hJ := Noba2018.Periodic.Bridges.joint_restart_at_observation L r T hT hc₁ hc₂ 0 hs _ hEv
    simpa only [Y,ν,p,S,Nat.zero_add,Nat.add_comm 1] using hJ
  have hEq (w : Ω) : ((S w : ℝ≥0∞) ≤ τ w) ↔ ∀ t < S w, 0 ≤ x+L.X t w := by
    change ((S w : ℝ≥0∞) ≤ ⨅ t : ℝ≥0, ⨅ (_ : riskProcess L x (fun _ _ => 0) t w < 0),
      (t : ℝ≥0∞)) ↔ _
    simp only [le_iInf_iff, ENNReal.coe_le_coe,riskProcess,sub_zero]
    constructor
    · intro h t ht
      exact le_of_not_gt (fun h' => (not_le_of_gt ht) (h t h'))
    · intro h t ht
      exact le_of_not_gt (fun h' => (not_lt_of_ge (h t h')) ht)
  let c (w : Ω) := if (H w).2.2 then ENNReal.ofReal (Real.exp (-q*((H w).1 : ℝ))) else 0
  have hmc : Measurable c := Measurable.ite
    ((measurable_snd.comp (measurable_snd.comp hmH)) (measurableSet_singleton true))
    (((measurable_const.mul (measurable_subtype_coe.comp (measurable_fst.comp hmH))).exp).ennreal_ofReal)
    measurable_const
  have hKW := hWeighted P K (fun w => (H w).2.1)
    (measurable_fst.comp (measurable_snd.comp hmH)) c hmc (fun B hB => by
      rw [hK B hB]
      apply lintegral_congr
      intro w
      dsimp [c,H,S,τ]
      by_cases h : (T 0 w : ℝ≥0∞) ≤ ruinTime L x (fun _ _ => 0) w <;> simp [h])
  have hCont (a : ℝ≥0 → ℝ) (U : ℕ → ℝ≥0) (z : ℝ)
      (ha : ∀ t, ContinuousWithinAt a (Ici t) t)
      (hp : 0 < U 0) (hm : StrictMono U) (hu : Tendsto U atTop atTop) :
      ∀ t, ContinuousWithinAt (pathBarrierSurplus a U z b) (Ici t) t := by
    intro t
    let g (s : ℝ≥0) := ∑' n, if U n ≤ s then pathBarrierPayment a U z b n else 0
    obtain ⟨k,hk⟩ := ((tendsto_atTop.1 hu (t+1)).exists)
    have hex : ∃ j, t < U j := ⟨k,(lt_add_of_pos_right _ zero_lt_one).trans_le hk⟩
    have H : g =ᶠ[𝓝[Ici t] t] (fun _ => g t) := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Nat.find_spec hex))] with s hst hsk
      unfold g
      apply tsum_congr
      intro n
      by_cases hn : U n ≤ t
      · rw [if_pos (hn.trans hst), if_pos hn]
      · have hk' : Nat.find hex ≤ n := Nat.find_min' _ (lt_of_not_ge hn)
        rw [if_neg (not_le_of_gt (hsk.trans_le (hm.monotone hk'))), if_neg hn]
    exact (continuousWithinAt_const.add (ha t)).sub ((tendsto_congr' H).2 tendsto_const_nhds)
  have hX' (w : Ω) (t : ℝ≥0) : ContinuousWithinAt (Y w).1 (Ici t) t := by
    have he : Tendsto (fun u : ℝ≥0 => S w+u) (𝓝[Ici t] t) (𝓝[Ici (S w+t)] (S w+t)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨continuousWithinAt_const.add continuousWithinAt_id,?_⟩
      have hh : ∀ᶠ u in 𝓝[Ici t] t, u ∈ Ici t := self_mem_nhdsWithin
      exact hh.mono (fun u hu => add_le_add_right (show t ≤ u from hu) (S w))
    exact ((L.rightCont w (S w+t)).tendsto.comp he).sub tendsto_const_nhds
  have he (w : Ω) (n : ℕ) : S w+(Y w).2 n = T (n+1) w :=
    add_tsub_cancel_of_le ((ht w).monotone (Nat.zero_le _))
  have hFirst (w : Ω) : 0 < (Y w).2 0 := tsub_pos_of_lt (ht w (Nat.zero_lt_succ 0))
  have hMono (w : Ω) : StrictMono (Y w).2 := by
    intro i j hij
    apply (add_lt_add_iff_left (S w)).1
    rw [he,he]
    exact ht w (Nat.succ_lt_succ hij)
  have hDiv (w : Ω) : Tendsto (Y w).2 atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [tendsto_atTop.1 ((hd w).comp (tendsto_add_atTop_nat 1)) (S w+u)] with n hn
    apply (add_le_add_iff_left (S w)).1
    rw [he]
    exact hn
  choose G hmG hG using fun n => Noba2018.Periodic.Bridges.path_barrier_earned_measurable q b n
  have hG₀ n z w : G n (z,p w) = pathBarrierEarned (p w).1 (p w).2 q z b n :=
    hG n z _ _ (L.rightCont w) (hCont _ _ z (L.rightCont w) (hT.2.2.1 w).1 (ht w) (hd w))
  have hG₁ n z w : G n (z,Y w) = pathBarrierEarned (Y w).1 (Y w).2 q z b n :=
    hG n z _ _ (hX' w) (hCont _ _ z (hX' w) (hFirst w) (hMono w) (hDiv w))
  constructor
  · intro n z
    have heq : (fun w => pathBarrierEarned (p w).1 (p w).2 q z b n) = fun w => G n (z,p w) :=
      funext fun w => (hG₀ n z w).symm
    rw [heq]
    exact (hmG n).comp (measurable_const.prodMk hp)
  exact Noba2018.Periodic.Bridges.cash_expectation_recursion P K q x b L.X T ht hd hp
    H hmH (fun w => by simp [H,S,hEq w]) Y hmY (fun _ => rfl) hP hKW G hmG hG₀ hG₁
