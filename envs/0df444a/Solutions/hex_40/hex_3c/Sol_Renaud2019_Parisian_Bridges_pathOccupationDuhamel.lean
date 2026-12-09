-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.pathOccupationDuhamel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T01:51:07.610252+00:00
-- url     : https://prove2.me/submissions/c15082bd-f29c-4e5d-8c4f-ae48339c8c57

import Theorems.hex_52.hex_fb.Thm_Renaud2019_Parisian_Bridges_integratedRateExponential
import Theorems.hex_a5.hex_54.Thm_Renaud2019_Parisian_Bridges_occupationDiscountDerivative
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section

open scoped Classical in
theorem solution {Ω : Type*} (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (hU : Measurable (fun t => U t ω)) (p q T : ℝ) (hp : 0 ≤ p) (hT : 0 ≤ T) :
    let A (t : ℝ) := (negativeOccupation U t.toNNReal ω).toReal
    Real.exp (-q*T-p*A T) = Real.exp (-(q+p)*T) +
      (∫ s in 0..T, p*(if 0 ≤ U s.toNNReal ω then 1 else 0) *
        Real.exp (-(q+p)*s-q*(T-s)-p*(A T-A s))) := by
  classical
  dsimp only
  let A (t : ℝ) := (negativeOccupation U t.toNNReal ω).toReal
  let B (t : ℝ) := t-A t
  let g (s : ℝ) := if 0 < s ∧ U s.toNNReal ω < 0 then (1:ℝ) else 0
  let b (s : ℝ) := if 0 ≤ U s.toNNReal ω then (1:ℝ) else 0
  have hA : ∀ t : ℝ, A t = ∫ s in (0:ℝ)..t,g s :=
    (Bridges.occupationDiscountDerivative U ω hU p q).1
  have hmU := hU.comp measurable_real_toNNReal
  have hg : Measurable g := Measurable.ite
    (measurableSet_Ioi.inter (hmU measurableSet_Iio)) measurable_const measurable_const
  have hb : Measurable b := Measurable.ite (hmU measurableSet_Ici) measurable_const measurable_const
  have hgB (s : ℝ) : g s ∈ Icc 0 1 := by by_cases h : 0 < s ∧ U s.toNNReal ω < 0 <;> simp [g,h]
  have hbB (s : ℝ) : b s ∈ Icc 0 1 := by by_cases h : 0 ≤ U s.toNNReal ω <;> simp [b,h]
  have hloc {f : ℝ → ℝ} (hf : Measurable f) (hfB : ∀ s, f s ∈ Icc (0:ℝ) 1) :
      LocallyIntegrable f volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    haveI : IsFiniteMeasure ((volume : Measure ℝ).restrict K) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
    exact Integrable.of_mem_Icc _ _ hf.aemeasurable (ae_of_all _ hfB)
  have hlocb := hloc hb hbB
  have hInt {f : ℝ → ℝ} (hf : Measurable f) (hfB : ∀ s, f s ∈ Icc (0:ℝ) 1)
      (u v : ℝ) : IntervalIntegrable f volume u v := by
    rw [intervalIntegrable_iff]
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict (uIoc u v)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact
        (measure_mono uIoc_subset_uIcc).trans_lt isCompact_uIcc.measure_lt_top⟩
    exact Integrable.of_mem_Icc _ _ hf.aemeasurable (ae_of_all _ hfB)
  have hIg := hInt hg hgB
  have hIb := hInt hb hbB
  have hB (t : ℝ) (ht : 0 ≤ t) : B t = ∫ s in (0:ℝ)..t,b s := by
    have hf : (∫ s in (0:ℝ)..t, (1:ℝ)-g s) = ∫ s in (0:ℝ)..t,b s := by
      rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      by_cases h : U s.toNNReal ω < 0
      · simp [g,b,hs.1,h,not_le_of_gt h]
      · simp [g,b,hs.1,h,le_of_not_gt h]
    dsimp only [B]
    rw [hA,← hf,intervalIntegral.integral_sub intervalIntegrable_const
      (hIg _ _)]
    simp
  have hBg (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) :
      0 ≤ B t-B s ∧ B t-B s ≤ t-s := by
    have ht := hs.trans hst
    have hV : B t-B s = ∫ u in s..t,b u := by
      rw [hB t ht,hB s hs,← intervalIntegral.integral_add_adjacent_intervals
        (hIb 0 s) (hIb s t)]
      ring
    rw [hV]
    refine ⟨intervalIntegral.integral_nonneg hst (fun u _ => (hbB u).1),?_⟩
    have e := intervalIntegral.integral_mono_on hst (hIb s t)
      (intervalIntegrable_const (c := (1:ℝ))) (fun u _ => (hbB u).2)
    simpa using e
  have hb0 : B 0 = 0 := by rw [hB 0 le_rfl]; simp
  have hBn (t : ℝ) (ht : t ∈ Icc 0 T) : 0 ≤ B t := by
    simpa only [hb0,sub_zero] using (hBg 0 t le_rfl ht.1).1
  have hLipB : LipschitzOnWith 1 B (Icc 0 T) := by
    intro s hs t ht
    simp only [ENNReal.coe_one,one_mul]
    rw [edist_dist,edist_dist,ENNReal.ofReal_le_ofReal_iff (dist_nonneg : 0 ≤ dist s t),
      Real.dist_eq,Real.dist_eq]
    rcases le_total s t with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos (by linarith [(hBg s t hs.1 h).1])]
      linarith [(hBg s t hs.1 h).2]
    · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (hBg t s ht.1 h).1]
      exact (hBg t s ht.1 h).2
  let K := Real.toNNReal p
  have hLip : LipschitzOnWith K (fun t => -p*B t) (Icc 0 T) := by
    intro s hs t ht
    have H := hLipB hs ht
    have hK : (K : ℝ≥0∞) = ENNReal.ofReal p := rfl
    rw [hK, edist_dist, edist_dist, ← ENNReal.ofReal_mul hp]
    apply ENNReal.ofReal_le_ofReal
    have e : dist (-p*B s) (-p*B t) = p * dist (B s) (B t) := by
      rw [Real.dist_eq,Real.dist_eq,← mul_sub,abs_mul,abs_neg,abs_of_nonneg hp]
    rw [e]
    apply mul_le_mul_of_nonneg_left _ hp
    simpa only [ENNReal.coe_one,one_mul,edist_dist,ENNReal.ofReal_le_ofReal_iff (dist_nonneg :
      0 ≤ dist s t)] using H
  have hDer : ∀ᵐ t : ℝ, t ∈ Icc 0 T → HasDerivAt B (b t) t := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hlocb,
      show ∀ᵐ t : ℝ ∂volume, t ≠ 0 from ae_iff.mpr (by simp)] with t hD ht htc
    have hpos : 0 < t := lt_of_le_of_ne htc.1 ht.symm
    apply (hD 0).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hpos] with s hs
    exact hB s hs.le
  have h := Bridges.integratedRateExponential T p hT hp b (hIb _ _)
    B hb0 hBn K hLip hDer
  let C := Real.exp (-(q+p)*T)
  have hE (s : ℝ) :
      C * Real.exp (p*(B T-B s)) = Real.exp (-(q+p)*s-q*(T-s)-p*(A T-A s)) := by
    unfold C B
    rw [← Real.exp_add]
    congr 1
    ring
  have hI : (∫ s in 0..T, p*b s*Real.exp (-(q+p)*s-q*(T-s)-p*(A T-A s))) =
      C * (∫ s in 0..T, p*b s*Real.exp (p*(B T-B s))) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    dsimp only
    rw [← hE]
    ring
  change _ = C + (∫ s in 0..T, p*b s*_)
  rw [hI,h,mul_sub,mul_one,← add_sub_assoc,add_comm C,add_sub_cancel_right]
  unfold C B
  rw [← Real.exp_add]
  congr 1
  ring
