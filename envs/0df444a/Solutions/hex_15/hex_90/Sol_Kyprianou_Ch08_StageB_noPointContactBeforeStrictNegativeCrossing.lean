-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.noPointContactBeforeStrictNegativeCrossing
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:20:45.247844+00:00
-- url     : https://prove2.me/submissions/678fb242-8305-4d72-81ae-ea0f713675cb

import Theorems.hex_2d.hex_d2.Thm_Kyprianou_Ch08_StageB_exponentialInfimumDepthCDFContinuousPositive
import Theorems.hex_ae.hex_09.Thm_AvramDividend_Classical_levy_running_infimum_joint_time_path_measurable
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Mathlib.Tactic.Linarith

open Filter MeasureTheory ProbabilityTheory Set AvramDividend.Classical
  Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

/-- No exact visit to a fixed strictly negative level occurs before
    strict downcrossing of that level, almost surely. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (X : SpectrallyNegativeLevy P F) (D : SpectrallyNegativeModel Ω P)
    (hEq : ∀ᵐ w ∂P, ∀ t, X.X t w = D.X t w)
    (x : ℝ) (hx : 0 < x) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, 0 < t → X.X t w = -x →
      tauMinus X.X (-x) w ≤ (t : WithTop ℝ≥0) := by
  let μ : Measure ℝ := expMeasure 1
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure zero_lt_one
  let H : Ω × ℝ → ℝ := fun p => -sInf {y : ℝ | ∃ s : ℝ≥0,
    s ≤ p.2.toNNReal ∧ y = X.X s p.1}
  let ρ := (P.prod μ).map H
  have hH : Measurable H :=
    (levy_running_infimum_joint_time_path_measurable X).comp
      (measurable_snd.real_toNNReal.prodMk measurable_fst)
  haveI : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_map hH.aemeasurable
  have hCont : ContinuousOn (cdf ρ) (Ioi 0) :=
    exponentialInfimumDepthCDFContinuousPositive P X D hEq 1 zero_lt_one
  have hC : ContinuousAt (cdf ρ) x :=
    (hCont x (show x ∈ Ioi (0 : ℝ) from hx)).continuousAt (Ioi_mem_nhds hx)
  have h0 : ρ {x} = 0 := by
    rw [← measure_cdf ρ, StieltjesFunction.measure_singleton,
      hC.continuousWithinAt.leftLim_eq, sub_self, ENNReal.ofReal_zero]
  let B : Set (Ω × ℝ) := H ⁻¹' {x}
  have hB : MeasurableSet B := (measurableSet_singleton x).preimage hH
  have hProd : (P.prod μ) B = 0 := by
    rw [← Measure.map_apply hH (measurableSet_singleton x)]
    exact h0
  have hSec := (Measure.measure_prod_null hB).mp hProd
  have hi (a b : ℝ) (ha : 0 < a) (hab : a < b) : 0 < μ (Ioo a b) := by
    let d := (a+b)/2
    have had : a < d := by dsimp [d]; linarith
    have hdb : d < b := by dsimp [d]; linarith
    have hsub : Ioc a d ⊆ Ioo a b := fun _ hs => ⟨hs.1,hs.2.trans_lt hdb⟩
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [← measure_cdf μ, StieltjesFunction.measure_Ioc, cdf_expMeasure_eq zero_lt_one,
      cdf_expMeasure_eq zero_lt_one, if_pos (ha.le.trans had.le), if_pos ha.le, ENNReal.ofReal_pos]
    linarith [Real.exp_lt_exp.mpr (show -(1*d) < -(1*a) by linarith)]
  filter_upwards [hSec] with w hw
  intro t ht hxt
  by_contra! hb
  let τ := tauMinus X.X (-x) w
  have hv : ∃ u : ℝ≥0, t < u ∧ (u : WithTop ℝ≥0) < τ := by
    rcases eq_or_ne τ ⊤ with hh | hh
    · exact ⟨t+1, lt_add_of_pos_right _ zero_lt_one, hh ▸ (WithTop.coe_lt_top (t+1))⟩
    · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hh
      have htu : t < u := WithTop.coe_lt_coe.mp (hb.trans_eq hu.symm)
      obtain ⟨v, hv, hvt⟩ := exists_between htu
      exact ⟨v,hv,(WithTop.coe_lt_coe.mpr hvt).trans_eq hu⟩
  obtain ⟨u, htu, hu⟩ := hv
  have hsub : Ioo (t : ℝ) (u : ℝ) ⊆ {z : ℝ | (w,z) ∈ B} := by
    intro z hz
    let a := z.toNNReal
    have hz0 : 0 ≤ z := t.coe_nonneg.trans hz.1.le
    have haZ : (a : ℝ) = z := Real.coe_toNNReal _ hz0
    have hta : t ≤ a := NNReal.coe_le_coe.mp (haZ ▸ hz.1.le)
    have hau : a < u := NNReal.coe_lt_coe.mp (haZ ▸ hz.2)
    let M : Set ℝ := {y | ∃ s : ℝ≥0, s ≤ a ∧ y = X.X s w}
    have hhit : -x ∈ M := ⟨t,hta,hxt.symm⟩
    have hSd : -x ≤ sInf M := by
      apply le_csInf ⟨-x,hhit⟩
      rintro y ⟨s,hs,rfl⟩
      by_contra! hneg
      have hs0 : 0 < s := pos_iff_ne_zero.mpr fun he => by
        rw [he,X.X_zero w] at hneg
        linarith
      exact (not_le.mpr ((WithTop.coe_lt_coe.mpr (hs.trans_lt hau)).trans hu))
        (sInf_le ⟨s,hs0,rfl,hneg⟩)
    have hinf : sInf M = -x :=
      le_antisymm (csInf_le (levy_path_bddBelow_finite_horizon X a w) hhit) hSd
    show H (w,z) = x
    change -sInf M = x
    rw [hinf,neg_neg]
  have hp := hi (t : ℝ) (u : ℝ) (NNReal.coe_lt_coe.mpr ht) (NNReal.coe_lt_coe.mpr htu)
  exact hp.ne' (le_antisymm (measure_mono hsub |>.trans_eq hw) bot_le)
