-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.finite_occupation_and_laplace_limit_force_zero_population
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T08:05:53.168381+00:00
-- url     : https://prove2.me/submissions/14b58160-f1e2-4605-ae6d-1024dc5ba812

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open Kyprianou.Ch10
set_option autoImplicit false

theorem solution (Y : Time → Mass) (q : Time) (hq : 0 < q)
    (hInt : (∫⁻ s in Ici (0 : ℝ), Y s.toNNReal ∂volume) ≠ ⊤)
    (L : ℝ) (hL : Tendsto (fun t => (expNegMass q (Y t)).toReal) atTop (𝓝 L)) :
    L = 1 ∧ Tendsto Y atTop (𝓝 0) := by
  let E (z : Mass) := (expNegMass q z).toReal
  have E1 (z : Mass) : E z ≤ 1 := by
    by_cases hz : z = ⊤
    · simp [E,expNegMass,hz]
    simp only [E,expNegMass,hz,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg q.coe_nonneg ENNReal.toReal_nonneg))
  have hL1 : L ≤ 1 := le_of_tendsto hL (Eventually.of_forall fun t => E1 (Y t))
  have hSmall (e : Time) (he : 0 < e) (a : Time) : ∃ t ≥ a, Y t < (e : Mass) := by
    by_contra! h
    have H : (∫⁻ s in Ici (a : ℝ), (e : Mass) ∂volume) ≤
        ∫⁻ s in Ici (0 : ℝ), Y s.toNNReal ∂volume := by
      calc
        _ ≤ ∫⁻ s in Ici (a : ℝ), Y s.toNNReal ∂volume := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (measurableSet_Ici (a := (a : ℝ)))] with s hs
          apply h s.toNNReal
          apply NNReal.coe_le_coe.mp
          rwa [Real.coe_toNNReal _ (a.coe_nonneg.trans hs)]
        _ ≤ _ := lintegral_mono_set (Ici_subset_Ici.mpr a.coe_nonneg)
    have hTop : (∫⁻ s in Ici (a : ℝ), (e : Mass) ∂volume) = ⊤ := by
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ici,
        ENNReal.mul_top (ENNReal.coe_ne_zero.mpr he.ne')]
    exact hInt (top_unique (hTop ▸ H))
  have hLow (e : Time) (z : Mass) (hz : z < (e : Mass)) :
      Real.exp (-((q : ℝ)*(e : ℝ))) ≤ E z := by
    have ht := ne_top_of_le_ne_top ENNReal.coe_ne_top hz.le
    have hh := ENNReal.toReal_mono ENNReal.coe_ne_top hz.le
    rw [ENNReal.coe_toReal] at hh
    simp only [E,expNegMass,ht,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hh q.coe_nonneg))
  have hHigh (e : Time) (z : Mass) (hz : (e : Mass) ≤ z) :
      E z ≤ Real.exp (-((q : ℝ)*(e : ℝ))) := by
    by_cases ht : z = ⊤
    · simpa only [E,expNegMass,ht,if_pos,ENNReal.toReal_zero] using Real.exp_nonneg _
    have hh := ENNReal.toReal_mono ht hz
    rw [ENNReal.coe_toReal] at hh
    simp only [E,expNegMass,ht,if_false,ENNReal.toReal_ofReal (Real.exp_nonneg _)]
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hh q.coe_nonneg))
  have hLim : L = 1 := by
    by_contra! H
    have hlt : L < 1 := lt_of_le_of_ne hL1 H
    let B := (L+1)/2
    have hLB : L < B := by dsimp [B]; linarith
    have hB1 : B < 1 := by dsimp [B]; linarith
    have He : Tendsto (fun e : Time => Real.exp (-((q : ℝ)*(e : ℝ)))) (𝓝[>] 0) (𝓝 1) := by
      have hC : Continuous (fun e : Time => Real.exp (-((q : ℝ)*(e : ℝ)))) := by fun_prop
      have HC : Tendsto (fun e : Time => Real.exp (-((q : ℝ)*(e : ℝ)))) (𝓝[>] (0:Time))
          (𝓝 (Real.exp (-((q : ℝ)*((0 : Time) : ℝ))))) :=
        hC.continuousAt.continuousWithinAt.tendsto
      simpa using HC
    have hE : ∀ᶠ e : Time in 𝓝[>] 0, B < Real.exp (-((q : ℝ)*(e : ℝ))) :=
      He.eventually_const_lt hB1
    have hpos : ∀ᶠ e : Time in 𝓝[>] 0, 0 < e := self_mem_nhdsWithin
    obtain ⟨e,he,hB⟩ := (hpos.and hE).exists
    obtain ⟨a,ha⟩ := eventually_atTop.mp (hL.eventually_lt_const hLB)
    obtain ⟨t,ht,htSmall⟩ := hSmall e he a
    exact (ha t ht).not_ge (hB.le.trans (hLow e (Y t) htSmall))
  refine ⟨hLim,?_⟩
  apply tendsto_order.mpr
  refine ⟨fun z hz => (not_lt_bot hz).elim,?_⟩
  intro z hz
  obtain ⟨e,he,hez⟩ := exists_between hz
  obtain ⟨r,hr,hre,hrz⟩ := ENNReal.lt_iff_exists_rat_btwn.mp (he.trans hez)
  let a := Real.toNNReal (r : ℝ)
  have ha : 0 < a := ENNReal.coe_lt_coe.mp hre
  have hExp : Real.exp (-((q : ℝ)*(a : ℝ))) < 1 :=
    Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (NNReal.coe_pos.mpr hq) (NNReal.coe_pos.mpr ha)))
  rw [hLim] at hL
  filter_upwards [hL.eventually_const_lt hExp] with t ht
  have hLo : Y t < (a : Mass) := lt_of_not_ge (fun ht' => ht.not_ge (hHigh a (Y t) ht'))
  exact hLo.trans hrz
