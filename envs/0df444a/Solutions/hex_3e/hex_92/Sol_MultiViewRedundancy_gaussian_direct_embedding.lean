-- Prove2me | solution 1 for MultiViewRedundancy.gaussian_direct_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:44:40.400134+00:00
-- url     : https://prove2.me/submissions/7e6da541-50c2-4755-81da-2b3a0b67d04e

import Mathlib
import Definitions.hex_e9.hex_26.Def_MultiViewRedundancy_Basic

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MultiViewRedundancy

theorem _root_.solution (v : ℝ≥0) (hv0 : 0 < v) (hv : (v : ℝ) < 1 / 2)
    (m : ℕ) (hm : 0 < m) :
    ∃ (η ψ : ℝ → Fin m → ℝ), Measurable η ∧ Measurable ψ ∧
      epsDirect (gaussianModel v) η ψ ≤
        ENNReal.ofReal (1 / m * ((1 + (v : ℝ)) ^ 2 / Real.sqrt (1 - 4 * (v : ℝ) ^ 2))) := by
  classical
  let s : ℝ≥0 := v+1
  let d : ℝ≥0 := 2*v+1
  let u : ℝ≥0 := s/d
  let k : ℝ := 1-2*(v:ℝ)
  have hk : 0 < k := by dsimp [k]; linarith
  have hs : 0 < s := by dsimp [s]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hu : 0 < u := div_pos hs hd
  have hrs : (0:ℝ) < s := hs
  have hrd : (0:ℝ) < d := hd
  have hrv : (0:ℝ) < v := hv0
  let A (h : ℝ) := (s:ℝ)/Real.sqrt d * Real.exp (h^2/d)
  let Q (h x : ℝ) := gaussianPDFReal h 1 x / gaussianPDFReal 0 s x
  have factor (h x : ℝ) : gaussianPDFReal 0 s x * Q h x ^ 2 =
      A h * gaussianPDFReal (2*(s:ℝ)*h/d) u x := by
    have hpos := gaussianPDFReal_pos 0 s x hs.ne'
    unfold Q
    rw [show ∀ a b : ℝ, 0 < b → b*(a/b)^2 = a^2/b by intros; field_simp <;> ring]
    · simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, A, mul_pow, mul_div_mul_comm,
        ← Real.exp_nat_mul, ← Real.exp_sub]
      rw [show ∀ a b c e : ℝ, a*b*(c*e) = (a*c)*(b*e) by intros; ring, ← Real.exp_add]
      congr 1
      · dsimp [u]
        push_cast
        simp only [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi)]
        rw [Real.sqrt_div hrs.le]
        have h1 := Real.sq_sqrt hrs.le
        field_simp <;> nlinarith
      · congr 1
        dsimp [u,s,d]
        push_cast
        field_simp <;> ring
    · exact hpos
  let H := gaussianReal 0 v
  let N := gaussianReal 0 1
  let S := gaussianReal 0 (v+1)
  have hmarg (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hm : (N.prod N).map f = N) :
      ((H.prod (N.prod N)).map (fun t => t.1 + f t.2)) = S := by
    have hmap := Measure.map_prod_map H (N.prod N) measurable_id hf
    rw [Measure.map_id, hm] at hmap
    have hc : (H.prod N).map (fun p => p.1 + p.2) = S := by
      simpa only [zero_add, Measure.conv, H, N, S] using
        (gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := v) (v₂ := 1))
    rw [hmap, Measure.map_map (by fun_prop) (measurable_id.prodMap hf)] at hc
    exact hc
  have hfirst : (gaussianModel v).fst = S := by
    unfold Measure.fst gaussianModel
    rw [Measure.map_map measurable_fst (by fun_prop)]
    exact hmarg Prod.fst measurable_fst (by simp [N])
  have hsecond : (gaussianModel v).snd = S := by
    unfold Measure.snd gaussianModel
    rw [Measure.map_map measurable_snd (by fun_prop)]
    exact hmarg Prod.snd measurable_snd (by simp [N])
  have hmix (A : Set (ℝ × ℝ)) (hA : MeasurableSet A) :
      gaussianModel v A = ∫⁻ h, ((gaussianReal h 1).prod (gaussianReal h 1)) A ∂H := by
    unfold gaussianModel
    rw [Measure.map_apply (by fun_prop) hA, Measure.prod_apply ((by fun_prop : Measurable
      (fun t : ℝ × ℝ × ℝ => (t.1+t.2.1,t.1+t.2.2))) hA)]
    apply lintegral_congr
    intro h
    have ht : N.map (h + ·) = gaussianReal h 1 := by
      simpa [N] using (gaussianReal_map_const_add (μ := 0) (v := 1) h)
    rw [← ht, Measure.map_prod_map N N (by fun_prop) (by fun_prop),
      Measure.map_apply (by fun_prop) hA]
    rfl

  let C := (s:ℝ)^2 / Real.sqrt (1-4*(v:ℝ)^2)
  let w : ℝ≥0 := ⟨(v:ℝ)*(d:ℝ)/k, (div_pos (mul_pos hrv hrd) hk).le⟩
  have hdet : 1-4*(v:ℝ)^2 = (d:ℝ)*k := by dsimp [d,k]; push_cast; ring
  have hA (h) : 0 ≤ A h := by dsimp [A]; positivity
  have hQ (h x) : 0 ≤ Q h x := div_nonneg (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _)
  have hC : 0 < C := by dsimp [C]; rw [hdet]; positivity
  have hwr : (w:ℝ) = (v:ℝ)*d/k := rfl
  have hw : 0 < w := by
    change (0:ℝ) < (w:ℝ)
    rw [hwr]
    exact div_pos (mul_pos hrv hrd) hk
  have factorH (h : ℝ) : gaussianPDFReal 0 v h * A h ^ 2 = C * gaussianPDFReal 0 w h := by
    simp only [gaussianPDFReal,A,C,sub_zero,mul_pow, ← Real.exp_nat_mul]
    rw [show ∀ a b c e : ℝ, (a*b)*(c*e) = (a*c)*(b*e) by intros; ring,
      ← Real.exp_add, ← mul_assoc]
    congr 1
    · rw [hdet,Real.sqrt_mul hrd.le]
      rw [hwr]
      simp only [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi), Real.sqrt_div (by positivity : 0 ≤ (v:ℝ)*d),
        Real.sqrt_mul hrv.le]
      field_simp <;> ring
    · congr 1
      rw [hwr]
      field_simp
      dsimp [d,k]
      push_cast
      ring
  have tilt (S' : ℝ≥0) (hs' : S' ≠ 0) (f : ℝ → ℝ) (hf : Measurable f)
      (c l : ℝ) (hc : 0 ≤ c) (u' : ℝ≥0) (hu' : u' ≠ 0)
      (h : ∀ x, gaussianPDFReal 0 S' x * f x = c * gaussianPDFReal l u' x) :
      (∫⁻ x, ENNReal.ofReal (f x) ∂gaussianReal 0 S') = ENNReal.ofReal c := by
    rw [gaussianReal_of_var_ne_zero _ hs', lintegral_withDensity_eq_lintegral_mul _
      (measurable_gaussianPDF _ _) hf.ennreal_ofReal]
    change (∫⁻ x, ENNReal.ofReal (gaussianPDFReal 0 S' x) * ENNReal.ofReal (f x)) = _
    simp_rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _), h,
      ENNReal.ofReal_mul hc]
    change (∫⁻ x, ENNReal.ofReal c * gaussianPDF l u' x) = _
    rw [lintegral_const_mul _ (measurable_gaussianPDF _ _), lintegral_gaussianPDF_eq_one _ hu', mul_one]
  have moment (h : ℝ) : (∫⁻ x, ENNReal.ofReal (Q h x ^ 2) ∂S) = ENNReal.ofReal (A h) :=
    tilt s hs.ne' _ (by dsimp [Q]; fun_prop) _ _ (hA h) u hu.ne' (factor h)
  have momentH : (∫⁻ h, ENNReal.ofReal (A h ^ 2) ∂H) = ENNReal.ofReal C :=
    tilt v hv0.ne' _ (by dsimp [A]; fun_prop) _ _ hC.le w hw.ne' factorH
  let ν := gaussianModel v
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
  let P := ν.fst.prod ν.snd
  have hP : P = S.prod S := by unfold P ν; rw [hfirst,hsecond]
  let T (p : ℝ × ℝ) (h : ℝ) := Q h p.1 * Q h p.2
  let D (p : ℝ × ℝ) (h : ℝ) := ENNReal.ofReal (T p h)
  have hT : Measurable (Function.uncurry T) := by dsimp [T,Q,Function.uncurry]; fun_prop
  have hD : Measurable (Function.uncurry D) := hT.ennreal_ofReal
  have hnon p h : 0 ≤ T p h := mul_nonneg (hQ _ _) (hQ _ _)
  have hsingle (h : ℝ) : S.withDensity (fun x => ENNReal.ofReal (Q h x)) = gaussianReal h 1 := by
    rw [show S = volume.withDensity (gaussianPDF 0 s) from gaussianReal_of_var_ne_zero _ hs.ne',
      ← withDensity_mul _ (measurable_gaussianPDF _ _) (by dsimp [Q]; fun_prop),
      gaussianReal_of_var_ne_zero _ one_ne_zero]
    apply withDensity_congr_ae
    filter_upwards with x
    change ENNReal.ofReal _ * ENNReal.ofReal _ = ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
    dsimp [Q]
    field_simp [(gaussianPDFReal_pos 0 s x hs.ne').ne']
  have hmix' : P.withDensity (fun p => ∫⁻ h, D p h ∂H) = ν := by
    ext U hU
    rw [withDensity_apply _ hU, lintegral_lintegral_swap hD.aemeasurable, show ν U = _ from hmix U hU]
    apply lintegral_congr
    intro h
    rw [← hsingle h,prod_withDensity (by dsimp [Q]; fun_prop) (by dsimp [Q]; fun_prop),withDensity_apply _ hU,hP]
    simp [D,T,ENNReal.ofReal_mul (hQ _ _)]
  have hrn := P.rnDeriv_withDensity (hD.lintegral_prod_right' (ν := H))
  dsimp only [Function.uncurry] at hrn
  rw [hmix'] at hrn
  have unbiased : ∀ᵐ p ∂P, ∫ h, T p h ∂H = densityRatio ν p.1 p.2 := by
    filter_upwards [hrn] with p hp
    change _ = (ν.rnDeriv P p).toReal
    rw [hp, ← integral_toReal (hD.of_uncurry_left.aemeasurable) (Filter.Eventually.of_forall fun h => ENNReal.ofReal_lt_top)]
    simp [D,hnon]

  have hsx (p : ℝ × ℝ) : Measurable (T p) := hT.of_uncurry_left
  have total : (∫⁻ p, ∫⁻ h, ENNReal.ofReal (T p h ^ 2) ∂H ∂P) = ENNReal.ofReal C := by
    rw [lintegral_lintegral_swap (hT.pow_const 2).ennreal_ofReal.aemeasurable, hP]
    convert momentH using 1
    apply lintegral_congr
    intro h
    simp only [T,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]
    have hf : Measurable (fun x => ENNReal.ofReal (Q h x ^ 2)) := by dsimp [Q]; fun_prop
    rw [lintegral_prod_mul hf.aemeasurable hf.aemeasurable, moment,
      ← ENNReal.ofReal_mul (hA h), sq]
  have hsections : ∀ᵐ p ∂P, MemLp (T p) 2 H := by
    have hf := ae_lt_top (μ := P) ((hT.pow_const 2).ennreal_ofReal.lintegral_prod_right' (ν := H))
      (total.trans_ne ENNReal.ofReal_ne_top)
    filter_upwards [hf] with p hp
    apply (memLp_two_iff_integrable_sq (hsx p).aestronglyMeasurable).2
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using
      integrable_toReal_of_lintegral_ne_top ((hsx p).pow_const 2).ennreal_ofReal.aemeasurable hp.ne
  have hvbound : (∫⁻ p, evariance (T p) H ∂P) ≤ ENNReal.ofReal C := by
    rw [← total]
    apply lintegral_mono_ae
    filter_upwards [hsections] with p hp
    rw [← ofReal_variance hp, ← ofReal_integral_eq_lintegral_ofReal hp.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (variance_le_expectation_sq hp.1)
  let μ := Measure.pi (fun _ : Fin m => H)
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  let avg (x : ℝ × ℝ) (v : Fin m → ℝ) := (m:ℝ)⁻¹ * ∑ i, T x (v i)
  have hmoment : ∀ᵐ x ∂P,
      (∫⁻ v, ENNReal.ofReal ((avg x v - densityRatio ν x.1 x.2)^2) ∂μ) =
        evariance (fun z => T x z) H / m := by
    filter_upwards [unbiased,hsections] with x hu hx
    let f := fun z => T x z
    let g := fun (i : Fin m) (v : Fin m → ℝ) => f (v i)
    have hg (i : Fin m) : MemLp (g i) 2 μ :=
      hx.comp_measurePreserving (measurePreserving_eval _ i)
    have hs : MemLp (∑ i, g i) 2 μ := memLp_finsetSum' _ fun i _ => hg i
    have ha : MemLp (avg x) 2 μ := by
      simpa [avg, g, f, Finset.sum_apply] using hs.const_mul ((m:ℝ)⁻¹)
    have hgi (i : Fin m) : ∫ v, g i v ∂μ = densityRatio ν x.1 x.2 := by
      rw [← hu]
      have he := (measurePreserving_eval (fun _ : Fin m => H) i).map_eq
      exact (integral_map_of_stronglyMeasurable (measurable_pi_apply i)
        (hsx x).stronglyMeasurable).symm.trans (congrArg (fun μ => ∫ z, f z ∂μ) he)
    have hmean : ∫ v, avg x v ∂μ = densityRatio ν x.1 x.2 := by
      unfold avg
      rw [integral_const_mul, integral_finsetSum]
      · change (m:ℝ)⁻¹ * ∑ i, (∫ v, g i v ∂μ) = _
        simp [hgi, hmR.ne']
      · exact fun i _ => (hg i).integrable (by norm_num)
    have hvar : variance (avg x) μ = variance f H / m := by
      change variance (fun v => (m:ℝ)⁻¹ * ∑ i, f (v i)) μ = _
      rw [variance_const_mul]
      have hp := variance_sum_pi (μ := fun _ : Fin m => H)
        (X := fun _ => f) (fun _ => hx)
      simp at hp
      rw [show (fun v : Fin m → ℝ => ∑ i, f (v i)) = ∑ i, g i by ext v; simp [g]]
      rw [show variance (∑ i, g i) μ = _ from hp]
      field_simp
    rw [← hmean, ← evariance_eq_lintegral_ofReal, ← ofReal_variance ha, hvar,
      ENNReal.ofReal_div_of_pos hmR, ofReal_variance hx]
    simp
  have hfun : Measurable (fun q : (Fin m → ℝ) × (ℝ × ℝ) =>
      ENNReal.ofReal ((avg q.2 q.1 - densityRatio ν q.2.1 q.2.2)^2)) := by
    dsimp [avg,T,Q,densityRatio]
    fun_prop
  have havg (p : ℝ × ℝ) (v : Fin m → ℝ) :
      (∑ i, Q (v i) p.1 / m * Q (v i) p.2) = avg p v := by
    simp only [avg,Finset.mul_sum,T,div_eq_mul_inv]
    apply Finset.sum_congr rfl
    intros
    ring

  let err (hs : Fin m → ℝ) := epsDirect ν (fun x i => Q (hs i) x / m) (fun z i => Q (hs i) z)
  have hmeas : Measurable err := by dsimp [err,epsDirect,innerEmb,Q,densityRatio]; fun_prop
  obtain ⟨hs,hhs⟩ := exists_le_lintegral (μ := μ) hmeas.aemeasurable
  refine ⟨_, _, ?_, ?_, hhs.trans ?_⟩
  · apply measurable_pi_lambda; intro i; dsimp [Q]; fun_prop
  · apply measurable_pi_lambda; intro i; dsimp [Q]; fun_prop
  unfold err epsDirect innerEmb
  simp_rw [havg]
  rw [lintegral_lintegral_swap hfun.aemeasurable,lintegral_congr_ae hmoment]
  simp only [div_eq_mul_inv] at hmoment ⊢
  rw [lintegral_mul_const' _ _ (by simp [hm.ne'])]
  apply (mul_le_mul_of_nonneg_right hvbound bot_le).trans_eq
  rw [show (1:ℝ) * (m:ℝ)⁻¹ * ((1+(v:ℝ))^2 * (Real.sqrt (1-4*(v:ℝ)^2))⁻¹) = C / m by
    dsimp [C,s]; push_cast; ring, ENNReal.ofReal_div_of_pos hmR]
  simp [div_eq_mul_inv]

end MultiViewRedundancy
