-- Prove2me | solution 1 for TargetingNoTransfers.threshold_price_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:25:52.910738+00:00
-- url     : https://prove2.me/submissions/ed16b9d0-5ea6-4b7e-b8e0-70cefb81c829

import Theorems.hex_0e.hex_ff.Thm_TargetingNoTransfers_threshold_representation
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
import Definitions.hex_80.hex_a4.Def_TargetingNoTransfers_TwoGoods
open MeasureTheory TargetingNoTransfers
open scoped MeasureTheory

private lemma simplex_meas : MeasurableSet (simplex 2) := by
  change MeasurableSet ({x : Pt 2 | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i = 1})
  apply MeasurableSet.inter
  · simp_rw [Set.ofPred_forall]; exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) (by fun_prop))
  · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)

private lemma on_simplex (P : Primitives 2) : ∀ᵐ θ ∂P.G, θ ∈ simplex 2 :=
  (ae_restrict_mem simplex_meas).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private lemma prob_law (P : Primitives 2) (hP : P.Standing) : IsProbabilityMeasure P.G := by
  have h := hP.2.2.1
  have hi : Integrable P.g ((volH 2).restrict (simplex 2)) := by
    by_contra hn
    have := integral_undef hn
    linarith [h.1]
  constructor
  rw [Primitives.G, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (h.2.1.mono fun _ hx => hx.le), h.1, ENNReal.ofReal_one]

private lemma no_tie (P : Primitives 2) (t : ℝ) : ∀ᵐ θ ∂P.G, θ 1 ≠ t := by
  apply Filter.Eventually.filter_mono (withDensity_absolutelyContinuous _ _).ae_le
  apply ae_iff.mpr
  rw [Measure.restrict_apply (by simpa using measurableSet_eq_fun (by fun_prop : Measurable (fun θ : Pt 2 => θ 1)) (measurable_const (a := t)))]
  have sub : {x : Pt 2 | ¬ x 1 ≠ t} ∩ simplex 2 ⊆ {mk ![1-t,t]} := by
    rintro θ ⟨hc, ht⟩
    have h1 : θ 1 = t := not_not.mp hc
    have hh := ht.2
    rw [Fin.sum_univ_two,h1] at hh
    apply Set.mem_singleton_iff.mpr
    ext i; fin_cases i <;> simp [mk,h1] <;> linarith
  apply measure_mono_null sub
  haveI := Measure.nullSingletonClass_hausdorff (Pt 2) (by norm_num : (0:ℝ)<1)
  simp [volH,hausdorffNorm]

private lemma threshold_int (P : Primitives 2) (z : ℝ) (i : Fin 2) :
    ∫ θ, thresholdRule z θ i ∂P.G = phi2 P z i := by
  fin_cases i
  · let S := {θ : Pt 2 | θ 1 ≤ z}
    have hm : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
    calc
      _ = ∫ θ, S.indicator (fun _ => z) θ ∂P.G := by
        apply integral_congr_ae
        filter_upwards [no_tie P z] with θ ht
        by_cases hz : θ 1 < z
        · simp [S,thresholdRule,hz,mk,Set.indicator,hz.le]
        · have h := lt_of_le_of_ne (le_of_not_gt hz) (Ne.symm ht)
          simp [S,thresholdRule,hz,mk,Set.indicator,h.not_ge]
      _ = _ := by rw [integral_indicator_const _ hm]; simp [phi2,mk,S,Measure.real,mul_comm]
  · let S := {θ : Pt 2 | z ≤ θ 1}
    have hm : MeasurableSet S := measurableSet_le (by fun_prop) (by fun_prop)
    calc
      _ = ∫ θ, S.indicator (fun _ => 1-z) θ ∂P.G := by
        apply integral_congr_ae
        apply Filter.Eventually.of_forall
        intro θ
        by_cases hz : θ 1 < z <;> simp [S,thresholdRule,hz,Set.indicator,mk,not_le.mpr, *]
      _ = _ := by rw [integral_indicator_const _ hm]; simp [phi2,mk,S,Measure.real,mul_comm]


private lemma scores (z : ℝ) (θ : Pt 2) (hθ : θ ∈ simplex 2) :
    dot θ (thresholdRule z θ) = max (θ 0 * z) (θ 1 * (1-z)) := by
  have h := hθ.2
  rw [Fin.sum_univ_two] at h
  by_cases hz : θ 1 < z
  · rw [thresholdRule, if_pos hz, max_eq_left (by nlinarith [show (θ 0 + θ 1)*z = z by rw [h, one_mul]] : θ 1 * (1-z) ≤ θ 0 * z)]
    simp [dot, Fin.sum_univ_two, mk]
  · rw [thresholdRule, if_neg hz, max_eq_right (by nlinarith [show (θ 0 + θ 1)*z = z by rw [h, one_mul]] : θ 0 * z ≤ θ 1 * (1-z))]
    simp [dot, Fin.sum_univ_two, mk]


private lemma threshold_coord_meas (i : Fin 2) : Measurable (fun p : Pt 2 × ℝ => thresholdRule p.2 p.1 i) := by
  have H (p : Pt 2 × ℝ) : thresholdRule p.2 p.1 i =
      if p.1 1 < p.2 then (mk ![p.2,0] : Pt 2) i else (mk ![0,1-p.2] : Pt 2) i := by
    by_cases h : p.1 1 < p.2 <;> simp [thresholdRule,h]
  simp_rw [H]
  apply Measurable.ite (measurableSet_lt (by fun_prop) (by fun_prop))
  all_goals fin_cases i <;> simp [mk] <;> fun_prop

private lemma cost_int (P : Primitives 2) (ν : Measure ℝ) [IsFiniteMeasure P.G] [IsFiniteMeasure ν]
    (hs : ∀ᵐ z ∂ν, z ∈ Set.Icc 0 1) (i : Fin 2) :
    Integrable (fun p : Pt 2 × ℝ => thresholdRule p.2 p.1 i) (P.G.prod ν) := by
  apply Integrable.of_bound (threshold_coord_meas i).aestronglyMeasurable 1
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with p hp
  change p.2 ∈ Set.Icc 0 1 at hp
  by_cases hh : p.1 1 < p.2 <;> fin_cases i <;> simp [thresholdRule,hh,mk,abs_of_nonneg hp.1,
    abs_of_nonneg (sub_nonneg.mpr hp.2),hp.1,hp.2]

private def gainFn (P : Primitives 2) (p : Pt 2 × ℝ) :=
  P.lam p.1 * max (p.2 * p.1 0) ((1-p.2)*p.1 1)

private lemma gain_int (P : Primitives 2) (hP : P.Standing) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hs : ∀ᵐ z ∂ν, z ∈ Set.Icc 0 1) :
    Integrable (gainFn P) (P.G.prod ν) := by
  letI := prob_law P hP
  obtain ⟨_,_,_,_,hm,hn,⟨C,hC⟩,_⟩ := hP
  apply Integrable.of_bound (by unfold gainFn; fun_prop) C
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (on_simplex P),
    Measure.quasiMeasurePreserving_snd.ae hs] with p hθ hz
  change p.1 ∈ simplex 2 at hθ
  change p.2 ∈ Set.Icc 0 1 at hz
  have h0 := hθ.1 0
  have h1 := hθ.1 1
  have he := hθ.2
  rw [Fin.sum_univ_two] at he
  have upper : max (p.2*p.1 0) ((1-p.2)*p.1 1) ≤ 1 :=
    max_le ((mul_le_of_le_one_left h0 hz.2).trans (by linarith))
      ((mul_le_of_le_one_left h1 (by linarith [hz.1])).trans (by linarith))
  rw [gainFn,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _ hθ) ((mul_nonneg hz.1 h0).trans (le_max_left _ _)))]
  exact (mul_le_of_le_one_right (hn _ hθ) upper).trans (hC _ hθ)

theorem solution (P : Primitives 2) (hP : P.Standing) (c : Pt 2)
    (hc : ∀ i, 0 ≤ c i) (hdual : ∀ z ∈ Set.Icc (0 : ℝ) 1, w2 P z ≤ dot c (phi2 P z)) :
    ∀ x, IsFeasible1 P.G P.s x → objective1 P.G P.lam x ≤ dot c P.s := by
  intro x hx
  letI := prob_law P hP
  obtain ⟨ν,hf,hs,heq⟩ := threshold_representation P x hx.1 hx.2.1
  letI := hf
  have fub (i : Fin 2) : ∫ z, phi2 P z i ∂ν = ∫ θ, x θ i ∂P.G := by
    simp_rw [← threshold_int]
    rw [← integral_integral_swap (f := fun θ z => thresholdRule z θ i) (cost_int P ν hs i)]
    exact integral_congr_ae (heq.mono fun θ hh => (hh i).symm)
  have hi (i : Fin 2) : Integrable (fun z => phi2 P z i) ν := by
    simp_rw [← threshold_int]; exact (cost_int P ν hs i).integral_prod_right
  have hprim := gain_int P hP ν hs
  have hw : objective1 P.G P.lam x = ∫ z, w2 P z ∂ν := by
    change (∫ θ, P.lam θ * dot θ (x θ) ∂P.G) = ∫ z, ∫ θ, gainFn P (θ,z) ∂P.G ∂ν
    rw [← integral_integral_swap (f := fun θ z => gainFn P (θ,z)) hprim]
    apply integral_congr_ae
    filter_upwards [heq,on_simplex P,(cost_int P ν hs 0).prod_right_ae,(cost_int P ν hs 1).prod_right_ae] with θ hx ht hi0 hi1
    rw [dot,Fin.sum_univ_two,hx 0,hx 1,← integral_const_mul,← integral_const_mul,
      ← integral_add (hi0.const_mul _) (hi1.const_mul _),← integral_const_mul]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro z
    have := scores z θ ht
    simp only [dot,Fin.sum_univ_two] at this
    simp [gainFn,this,mul_comm z,mul_comm (1-z)]
  rw [hw]
  have hupper := integral_mono_ae (show Integrable (w2 P) ν from hprim.integral_prod_right)
    (show Integrable (fun z => dot c (phi2 P z)) ν from
      by simp only [dot,Fin.sum_univ_two]; exact ((hi 0).const_mul _).add ((hi 1).const_mul _))
    (hs.mono fun z hz => hdual z hz)
  apply hupper.trans
  simp only [dot,Fin.sum_univ_two,integral_add ((hi 0).const_mul _) ((hi 1).const_mul _),
    integral_const_mul, fub]
  exact add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 0).2 (hc 0)) (mul_le_mul_of_nonneg_left (hx.2.2 1).2 (hc 1))
