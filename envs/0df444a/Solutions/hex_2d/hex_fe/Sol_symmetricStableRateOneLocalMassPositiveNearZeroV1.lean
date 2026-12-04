-- Prove2me | solution 1 for symmetricStableRateOneLocalMassPositiveNearZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T19:48:22.365335+00:00
-- url     : https://prove2.me/submissions/86329d05-3344-4e49-8d21-2ac6a864bbe0

import Mathlib
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Theorems.hex_ca.hex_8c.Thm_Kyprianou_Ch07_cosineIntegralOfTentWindowV1
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology FourierTransform
set_option autoImplicit false

private theorem integralCosineRepresentationAgainstProbabilityV1
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (G K : ℝ → ℝ) (hK : Integrable K volume) (hk : Measurable K)
    (c : ℝ)
    (hG : ∀ x, G x = ∫ u : ℝ, K u * Real.cos (c*u*x) ∂volume) :
    (∫ x, G x ∂M) = ∫ u : ℝ, K u * (charFun M (c*u)).re ∂volume := by
  have hC (u x : ℝ) : (Complex.exp ((↑(c*u):ℂ) * (x:ℂ) * Complex.I)).re =
      Real.cos (c*u*x) := by
    simp [Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have hChar (u : ℝ) : (charFun M (c*u)).re = ∫ x, Real.cos (c*u*x) ∂M := by
    rw [charFun_apply_real]
    have hi : Integrable (fun x : ℝ => Complex.exp ((↑(c*u):ℂ) * (x:ℂ) * Complex.I)) M := by
      apply (integrable_const (1:ℝ)).mono' (by fun_prop)
      filter_upwards [] with x
      simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
    have he := integral_re hi
    change (∫ x, (Complex.exp ((↑(c*u):ℂ) * (x:ℂ) * Complex.I)).re ∂M) =
      (∫ x, Complex.exp ((↑(c*u):ℂ) * (x:ℂ) * Complex.I) ∂M).re at he
    rw [← he]
    exact integral_congr_ae (Eventually.of_forall (hC u))
  rw [show G = (fun x => ∫ u : ℝ, K u * Real.cos (c*u*x) ∂volume) from funext hG]
  have hb : Integrable (fun s : ℝ × ℝ => ‖K s.2‖) (M.prod volume) :=
    hK.norm.comp_snd M
  have hm : Measurable (fun s : ℝ × ℝ => K s.2 * Real.cos (c*s.2*s.1)) := by
    fun_prop
  have hi : Integrable (fun s : ℝ × ℝ => K s.2 * Real.cos (c*s.2*s.1)) (M.prod volume) := by
    apply hb.mono' hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro s
    rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  change (∫ x, K u * Real.cos (c*u*x) ∂M) = K u * (charFun M (c*u)).re
  rw [integral_const_mul,hChar]


private theorem continuousRealFourierInverseIsCosineIntegralV1
    (F K : ℝ → ℝ) (hFc : Continuous F) (hFi : Integrable F volume)
    (hKi : Integrable K volume) (hKm : Measurable K)
    (hFK : 𝓕 (fun x : ℝ => (F x : ℂ)) = fun u : ℝ => (K u : ℂ)) :
    ∀ x : ℝ, F x = ∫ u : ℝ, K u * Real.cos ((2*Real.pi)*u*x) := by
  have hFc' : Continuous (fun x : ℝ => (F x : ℂ)) := Complex.continuous_ofReal.comp hFc
  have hFi' : Integrable (fun x : ℝ => (F x : ℂ)) volume := by
    apply hFi.norm.mono' ((Complex.continuous_ofReal.comp hFc).aestronglyMeasurable)
    exact Eventually.of_forall (fun x => by simp)
  have hKi' : Integrable (fun u : ℝ => (K u : ℂ)) volume := by
    apply hKi.norm.mono' ((Complex.continuous_ofReal.measurable.comp hKm).aestronglyMeasurable)
    exact Eventually.of_forall (fun u => by simp)
  have hF := hFc'.fourierInv_fourier_eq hFi' (hFK.symm ▸ hKi')
  intro x
  have hx := congrFun hF x
  rw [hFK,Real.fourierInv_eq'] at hx
  have hInner (u : ℝ) : inner ℝ u x = u*x := by simp [Real.inner_apply,mul_comm]
  simp_rw [hInner] at hx
  let A (u : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * (u*x)) * Complex.I) • (K u : ℂ)
  have hAi : Integrable A volume := by
    apply hKi.norm.mono' (show AEStronglyMeasurable A volume from
      (show Measurable A from by dsimp [A]; fun_prop).aestronglyMeasurable)
    apply Eventually.of_forall
    intro u
    simp [A,norm_smul,Complex.norm_exp,Complex.mul_re]
  change (∫ u, A u) = (F x:ℂ) at hx
  have hRe := integral_re hAi
  change (∫ u, (A u).re) = (∫ u, A u).re at hRe
  rw [hx,Complex.ofReal_re] at hRe
  rw [← hRe]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  simp [A,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.exp_re,mul_assoc,mul_left_comm,mul_comm]


private theorem normalizedTentFourierSincSquaredV1 (r : ℝ) (hr : 0 < r) :
    let G (x : ℝ) := max 0 (r-|x|)/r^2
    let K (u : ℝ) := Real.sinc (Real.pi*r*u)^2
    Continuous G ∧ Integrable G volume ∧
      (𝓕 (fun x => (G x:ℂ))) = (fun u => (K u:ℂ)) := by
  classical
  let F (x : ℝ) := max 0 (r-|x|)
  let G (x : ℝ) := F x/r^2
  let Gc (x : ℝ) : ℂ := G x
  let K (u : ℝ) := Real.sinc (Real.pi*r*u)^2
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hs : Function.support F ⊆ Icc (-r) r := by
    intro x hx
    by_contra! hbad
    have habs : r < |x| := lt_of_not_ge (fun h => hbad (abs_le.mp h))
    exact hx (max_eq_left (sub_nonpos.mpr habs.le))
  have hcpt : HasCompactSupport F := by
    apply HasCompactSupport.intro isCompact_Icc
    intro x hx
    exact Function.notMem_support.mp (notMem_subset hs hx)
  have hFi : Integrable F volume := hF.integrable_of_hasCompactSupport hcpt
  have hG : Continuous G := hF.div_const _
  have hGi : Integrable G volume := hFi.div_const _
  have hGc : Integrable Gc volume := by
    apply hGi.norm.mono' ((Complex.continuous_ofReal.comp hG).aestronglyMeasurable)
    exact Eventually.of_forall (fun x => by simp [Gc])
  change Continuous G ∧ Integrable G volume ∧ 𝓕 Gc = _
  refine ⟨hG,hGi,?_⟩
  funext u
  let c := 2*Real.pi*u
  let J (x : ℝ) : ℂ := Complex.exp (↑(-c*x) * Complex.I) * Gc x
  have hJ : Integrable J volume := by
    apply hGc.norm.mono' (by
      have : Continuous J := by dsimp only [J,Gc]; fun_prop
      exact this.aestronglyMeasurable)
    exact Eventually.of_forall (fun x => by simp [J,norm_mul,Complex.norm_exp,Complex.mul_re])
  have hInt : 𝓕 Gc u = ∫ x, J x := by
    rw [Real.fourier_eq']
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change Complex.exp (↑(-2 * Real.pi * inner ℝ x u) * Complex.I) • Gc x = J x
    rw [smul_eq_mul,show inner ℝ x u = x*u from by simp [Real.inner_apply,mul_comm]]
    unfold J c
    congr 2
    push_cast
    ring
  have hExp (x : ℝ) :
      (Complex.exp (↑(-c*x) * Complex.I)).re = Real.cos (c*x) ∧
      (Complex.exp (↑(-c*x) * Complex.I)).im = -Real.sin (c*x) := by
    constructor <;> simp [Complex.mul_re,Complex.mul_im,Complex.exp_re,Complex.exp_im,neg_mul]
  have hjr (x : ℝ) : (J x).re = (F x/r^2) * Real.cos (c*x) := by
    change (Complex.exp (↑(-c*x) * Complex.I) * (↑(G x):ℂ)).re = G x * Real.cos (c*x)
    rw [Complex.mul_re,(hExp x).1,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_comm]
  have hji (x : ℝ) : (J x).im = -(F x/r^2) * Real.sin (c*x) := by
    change (Complex.exp (↑(-c*x) * Complex.I) * (↑(G x):ℂ)).im = -(G x) * Real.sin (c*x)
    rw [Complex.mul_im,(hExp x).2,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    ring
  apply Complex.ext
  · rw [hInt,Complex.ofReal_re]
    have hh := integral_re hJ
    change (∫ x, (J x).re) = (∫ x, J x).re at hh
    rw [← hh]
    simp_rw [hjr]
    have hR :
        (∫ x : ℝ, (F x/r^2) * Real.cos (c*x)) =
        (r^2)⁻¹ * ∫ x in Icc (-r) r, (r-|x|)*Real.cos (c*x) := by
      calc
        _ = ∫ x : ℝ, (r^2)⁻¹ * (F x * Real.cos (c*x)) := by
          apply integral_congr_ae
          apply Eventually.of_forall
          intro x
          change (F x/r^2)*Real.cos (c*x) = (r^2)⁻¹ * (F x*Real.cos (c*x))
          rw [div_eq_mul_inv]
          ring
        _ = (r^2)⁻¹ * ∫ x : ℝ, F x * Real.cos (c*x) := integral_const_mul _ _
        _ = _ := by
          congr 1
          rw [← integral_indicator measurableSet_Icc]
          apply integral_congr_ae
          apply Eventually.of_forall
          intro x
          by_cases hx : x ∈ Icc (-r) r
          · rw [indicator_of_mem hx]
            simp only [F,max_eq_right (sub_nonneg.mpr (abs_le.mpr hx))]
          · rw [indicator_of_notMem hx]
            have hFx : F x = 0 := Function.notMem_support.mp (notMem_subset hs hx)
            simp [hFx]
    rw [hR,show (∫ x : ℝ in Icc (-r) r, (r - |x|) * Real.cos (c*x)) =
      ∫ x : ℝ in Icc (-r) r, (r - |x|) * Real.cos (x*c) from by
        simp only [mul_comm c],Kyprianou.Ch07.cosineIntegralOfTentWindowV1 r c hr.le]
    by_cases hu : u = 0
    · subst u
      simp [c,K,hr.ne']
    · have hp := Real.pi_pos.ne'
      have hcx : c ≠ 0 := by dsimp [c]; exact mul_ne_zero (mul_ne_zero (by norm_num) hp) hu
      have harg : Real.pi*r*u ≠ 0 := mul_ne_zero (mul_ne_zero hp hr.ne') hu
      rw [if_neg hcx,Real.sinc_of_ne_zero harg]
      have ha : r*c = 2*(Real.pi*r*u) := by dsimp [c]; ring
      rw [ha,Real.cos_two_mul]
      have ht : Real.sin (Real.pi*r*u)^2 + Real.cos (Real.pi*r*u)^2 = 1 := Real.sin_sq_add_cos_sq _
      have hNum : 2*(1-(2*Real.cos (Real.pi*r*u)^2-1)) = 4*Real.sin (Real.pi*r*u)^2 := by nlinarith
      rw [hNum]
      dsimp [c]
      field_simp [hp,hr.ne',hu] <;> ring
  · rw [hInt,Complex.ofReal_im]
    have hh := integral_im hJ
    change (∫ x, (J x).im) = (∫ x, J x).im at hh
    rw [← hh]
    let I (x : ℝ) := (J x).im
    have hodd (x : ℝ) : I (-x) = -I x := by dsimp only [I]; rw [hji,hji,mul_neg,Real.sin_neg]; simp [F]
    have he : (∫ x, I (-x)) = ∫ x, I x := integral_neg_eq_self I volume
    simp_rw [hodd,integral_neg] at he
    change (∫ x : ℝ, I x) = 0
    linarith


private theorem symmetricStableRateOneResolventFourierIntegrableV1
    (α c : ℝ) (hα : 1 < α) (hc : 0 < c) :
    Integrable (fun θ : ℝ => ((1:ℂ)/(1+((c*|θ|^α:ℝ):ℂ))).re) volume := by
  let f (θ : ℝ) := (1+c*|θ|^α)⁻¹
  have he (θ : ℝ) : ((1:ℂ)/(1+((c*|θ|^α:ℝ):ℂ))).re = f θ := by
    dsimp [f]
    rw [one_div,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_inv,Complex.ofReal_re]
  simp_rw [he]
  have hpos (θ : ℝ) : 0 < 1+c*|θ|^α :=
    zero_lt_one.trans_le (le_add_of_nonneg_right (mul_nonneg hc.le (Real.rpow_nonneg (abs_nonneg _) _)))
  have hcont : Continuous f := by
    apply Continuous.inv₀
    · have hh : Continuous (fun θ : ℝ => |θ|^α) :=
        continuous_abs.rpow_const (fun θ => Or.inr (by linarith))
      exact continuous_const.add (continuous_const.mul hh)
    · exact fun θ => (hpos θ).ne'
  have htail : IntegrableOn f (Ioi (1:ℝ)) volume := by
    have hb : IntegrableOn (fun θ : ℝ => c⁻¹ * θ ^ (-α)) (Ioi (1:ℝ)) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).const_mul _
    refine Integrable.mono' hb hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ hθ
    change 1 < θ at hθ
    have ht : 0 < θ := zero_lt_one.trans hθ
    have hp : 0 < c*θ^α := mul_pos hc (Real.rpow_pos_of_pos ht _)
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hpos θ).le)]
    change (1+c*|θ|^α)⁻¹ ≤ c⁻¹ * θ^(-α)
    rw [abs_of_pos ht,Real.rpow_neg ht.le,← mul_inv]
    exact inv_anti₀ hp (le_add_of_nonneg_left zero_le_one)
  have hneg' : IntegrableOn (f ∘ Neg.neg) ((Neg.neg : ℝ → ℝ) ⁻¹' Ioi (1:ℝ)) volume :=
    (MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _)
      (Homeomorph.neg ℝ).measurableEmbedding).2 htail
  have hneg : IntegrableOn f (Iio (-1:ℝ)) volume := by
    have hset : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (1:ℝ) = Iio (-1:ℝ) := by
      apply Set.ext; intro θ
      change 1 < -θ ↔ θ < -1
      constructor <;> intro h <;> linarith
    have hfeq : (f ∘ Neg.neg) = f := by funext θ; simp [f]
    simpa only [hset,hfeq] using hneg'
  have hi : IntegrableOn f (Icc (-1:ℝ) 1) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hu : Iio (-1:ℝ) ∪ Icc (-1) 1 ∪ Ioi 1 = univ := by
    apply eq_univ_of_forall
    intro θ
    rcases lt_trichotomy θ (-1) with h|h|h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr (by simp [h]))
    · by_cases ht : θ ≤ 1
      · exact Or.inl (Or.inr ⟨h.le,ht⟩)
      · exact Or.inr (lt_of_not_ge ht)
  rw [← integrableOn_univ,← hu]
  exact (hneg.union hi).union htail

private theorem characteristicTranslateBySubV1
    (M : Measure ℝ) [IsProbabilityMeasure M] (x θ : ℝ) :
    charFun (M.map (fun y : ℝ => y-x)) θ =
      charFun M θ * Complex.exp (-((θ:ℂ)*(x:ℂ)*Complex.I)) := by
  rw [charFun_apply_real,charFun_apply_real,integral_map (by fun_prop) (by fun_prop),
    ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem positiveRealFourierGivesLocalMassNearZeroV1
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (hPos : ∀ θ, 0 < (charFun M θ).re)
    (hReal : ∀ θ, (charFun M θ).im = 0)
    (hInt : Integrable (fun θ : ℝ => (charFun M θ).re) volume) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ioo (-ε) ε, ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal δ ≤ ENNReal.ofReal ((2:ℝ)^(n+1)) *
        M (Icc (x-((2:ℝ)^(n+1))⁻¹) (x+((2:ℝ)^(n+1))⁻¹)) := by
  classical
  let a (n : ℕ) : ℝ := 2^(n+1)
  let r (n : ℕ) : ℝ := (a n)⁻¹
  let c : ℝ := 2*Real.pi
  let F (u : ℝ) := (charFun M (c*u)).re
  let G (n : ℕ) (x : ℝ) := max 0 (r n - |x|)/(r n)^2
  let K (n : ℕ) (u : ℝ) := (Real.sinc (Real.pi*r n*u))^2
  let H (x : ℝ) := ∫ u : ℝ, F u * Real.cos ((c*u)*x)
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hr (n : ℕ) : 0 < r n := inv_pos.mpr (ha n)
  have hc : 0<c := by dsimp [c]; positivity
  have hcF : Continuous F := Complex.continuous_re.comp (continuous_charFun.comp (continuous_const.mul continuous_id))
  have hFi : Integrable F volume := hInt.comp_mul_left' hc.ne'
  have hF (x : ℝ) : 0 < F x := hPos _
  have hKcont (n : ℕ) : Continuous (K n) := (Real.continuous_sinc.comp (continuous_const.mul continuous_id)).pow 2
  have hKpos (n : ℕ) (x : ℝ) : 0 ≤ K n x := sq_nonneg _
  have hK1 (n : ℕ) (x : ℝ) : K n x ≤ 1 := by
    dsimp only [K]
    nlinarith [Real.neg_one_le_sinc (Real.pi*r n*x),Real.sinc_le_one (Real.pi*r n*x),
      mul_nonneg (sub_nonneg.mpr (Real.sinc_le_one (Real.pi*r n*x)))
        (by linarith [Real.neg_one_le_sinc (Real.pi*r n*x)] : 0 ≤ 1 + Real.sinc (Real.pi*r n*x))]
  have hKbase : Integrable (fun x => (Real.sinc x)^2) volume := by
    apply (integrable_inv_one_add_sq.const_mul 2).mono'
      (Real.continuous_sinc.pow 2).aestronglyMeasurable
    apply Eventually.of_forall
    intro x
    change ‖Real.sinc x ^ 2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change Real.sinc x ^ 2 ≤ 2*(1+x^2)⁻¹
    rw [← div_eq_mul_inv]
    have hden : (0:ℝ) < 1+x^2 := by positivity
    by_cases hx : x^2 ≤ 1
    · calc
        _ ≤ 1 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr (Real.sinc_le_one x))
            (by linarith [Real.neg_one_le_sinc x] : 0 ≤ 1 + Real.sinc x)]
        (1:ℝ) ≤ 2/(1+x^2) := (le_div_iff₀ hden).mpr (by nlinarith)
    · have hx0 : x ≠ 0 := fun h => hx (by simp [h])
      have hs : Real.sin x^2 ≤ 1 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr (Real.sin_le_one x))
          (by linarith [Real.neg_one_le_sin x] : 0 ≤ 1+Real.sin x)]
      rw [Real.sinc_of_ne_zero hx0,div_pow]
      calc
        _ ≤ (1:ℝ)/x^2 := div_le_div_of_nonneg_right hs (sq_nonneg _)
        _ ≤ 2/(1+x^2) := (div_le_div_iff₀ (sq_pos_of_ne_zero hx0) hden).2 (by nlinarith [le_of_not_ge hx])
  have hKi (n : ℕ) : Integrable (K n) volume :=
    hKbase.comp_mul_left' (show Real.pi*r n ≠ 0 from (mul_pos Real.pi_pos (hr n)).ne')
  have hR0 : Tendsto r atTop (𝓝 0) := by
    simpa only [r,a,← inv_pow,Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ ((2:ℝ)⁻¹) by norm_num)
        (show (2:ℝ)⁻¹ < 1 by norm_num)).comp (tendsto_add_atTop_nat 1)
  have hKL (u : ℝ) : Tendsto (fun n => K n u) atTop (𝓝 1) := by
    have hC : Continuous (fun v : ℝ => (Real.sinc (Real.pi*v*u))^2) :=
      (Real.continuous_sinc.comp (by fun_prop)).pow 2
    simpa [Function.comp_def,K] using (hC.continuousAt (x := 0)).tendsto.comp hR0
  have habs (v : ℝ) : ‖Real.cos v‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hH0 : 0 < H 0 := by
    unfold H
    simp only [mul_zero,Real.cos_zero,mul_one]
    apply (integral_pos_iff_support_of_nonneg (fun u => (hF u).le) hFi).mpr
    have hs : Function.support F = univ := eq_univ_of_forall (fun u => (hF u).ne')
    rw [hs]
    simp
  have hHt : Tendsto H (𝓝 (0:ℝ)) (𝓝 (H 0)) := by
    unfold H
    apply tendsto_integral_filter_of_dominated_convergence (bound := F)
    · exact Eventually.of_forall (fun x => (hcF.mul (by fun_prop : Continuous (fun u : ℝ => Real.cos (c*u*x)))).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro x
      apply Eventually.of_forall
      intro u
      rw [norm_mul,Real.norm_of_nonneg (hF u).le]
      exact mul_le_of_le_one_right (hF u).le (habs _)
    · exact hFi
    · apply Eventually.of_forall
      intro u
      exact (show Continuous (fun x : ℝ => F u * Real.cos (c*u*x)) by fun_prop).continuousAt.tendsto
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp (hHt (eventually_gt_nhds hH0))
  refine ⟨ε,hε,?_⟩
  intro x hx
  have hHx : 0 < H x := hsub (by
    change dist x 0 < ε
    rw [Real.dist_eq,sub_zero,abs_lt]
    exact hx)
  let Q := M.map (fun y : ℝ => y-x)
  have hm : Measurable (fun y : ℝ => y-x) := by fun_prop
  letI : IsProbabilityMeasure Q := Measure.isProbabilityMeasure_map hm.aemeasurable
  have hQ (u : ℝ) : (charFun Q (c*u)).re = F u * Real.cos (c*u*x) := by
    unfold Q
    rw [characteristicTranslateBySubV1 M x (c*u),Complex.mul_re,hReal (c*u),zero_mul,sub_zero]
    congr 1
    simp [Complex.exp_re,Complex.mul_re,Complex.mul_im,Real.cos_neg]
  have hEq (n : ℕ) : (∫ y, G n y ∂Q) = ∫ u : ℝ, K n u * (F u * Real.cos (c*u*x)) := by
    obtain ⟨hGc,hGi,hTransform⟩ := normalizedTentFourierSincSquaredV1 (r n) (hr n)
    have hCos := continuousRealFourierInverseIsCosineIntegralV1 (G n) (K n) hGc hGi
      (hKi n) (hKcont n).measurable hTransform
    have hBochner := integralCosineRepresentationAgainstProbabilityV1 Q (G n) (K n)
      (hKi n) (hKcont n).measurable c (by simpa only [c] using hCos)
    simpa only [hQ] using hBochner
  have hLimit : Tendsto (fun n => ∫ y, G n y ∂Q) atTop (𝓝 (H x)) := by
    simp only [hEq,H]
    apply tendsto_integral_filter_of_dominated_convergence (bound := F)
    · exact Eventually.of_forall (fun n => ((hKcont n).mul (hcF.mul
        (by fun_prop : Continuous (fun u : ℝ => Real.cos (c*u*x))))).aestronglyMeasurable)
    · apply Eventually.of_forall
      intro n
      apply Eventually.of_forall
      intro u
      have hu : 0 ≤ F u := (hF u).le
      rw [norm_mul,norm_mul,Real.norm_of_nonneg (hKpos n u), Real.norm_of_nonneg hu]
      have hb : F u * ‖Real.cos (c*u*x)‖ ≤ F u := mul_le_of_le_one_right hu (habs _)
      exact (mul_le_mul_of_nonneg_left hb (hKpos n u)).trans
        (mul_le_of_le_one_left hu (hK1 n u))
    · exact hFi
    · apply Eventually.of_forall
      intro u
      simpa only [one_mul] using (hKL u).mul_const (F u * Real.cos (c*u*x))
  have hUpper (n : ℕ) :
      ENNReal.ofReal (∫ y, G n y ∂Q) ≤ ENNReal.ofReal (a n) *
        M (Icc (x-r n) (x+r n)) := by
    let B : Set ℝ := {y | |y| ≤ r n}
    have hBm : MeasurableSet B := measurableSet_le continuous_abs.measurable measurable_const
    have hSet : (fun y : ℝ => y-x) ⁻¹' B = Icc (x-r n) (x+r n) := by
      ext y
      change |y-x| ≤ r n ↔ x-r n ≤ y ∧ y ≤ x+r n
      rw [abs_le]
      constructor <;> rintro ⟨hl,hu⟩ <;> exact ⟨by linarith,by linarith⟩
    have hQB : Q B = M (Icc (x-r n) (x+r n)) := by
      rw [Measure.map_apply hm hBm,hSet]
    have hDiv : r n/(r n)^2 = a n := by
      change (a n)⁻¹ / ((a n)⁻¹)^2 = a n
      field_simp [(ha n).ne'] <;> ring
    obtain ⟨hGc,_,_⟩ := normalizedTentFourierSincSquaredV1 (r n) (hr n)
    have h0 (y : ℝ) : 0 ≤ G n y := div_nonneg (le_max_left _ _) (sq_nonneg _)
    have hBound (y : ℝ) : G n y ≤ a n := by
      rw [← hDiv]
      exact div_le_div_of_nonneg_right
        (max_le (hr n).le (sub_le_self _ (abs_nonneg _))) (sq_nonneg _)
    have hGM : Integrable (G n) Q := by
      apply (integrable_const (a n)).mono' hGc.aestronglyMeasurable
      exact Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (h0 y)]; exact hBound y
    rw [ofReal_integral_eq_lintegral_ofReal hGM (Eventually.of_forall h0),← hQB]
    have he : (∫⁻ y, B.indicator (fun _ => ENNReal.ofReal (a n)) y ∂Q) =
        ENNReal.ofReal (a n)*Q B := by
      rw [lintegral_indicator hBm,lintegral_const,Measure.restrict_apply_univ]
    rw [← he]
    apply lintegral_mono
    intro y
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy]
      exact ENNReal.ofReal_le_ofReal (hBound y)
    · have hh : r n - |y| ≤ 0 := sub_nonpos.mpr (le_of_not_ge hy)
      rw [indicator_of_notMem hy]
      simp [G,max_eq_left hh]
  refine ⟨H x/2,half_pos hHx,?_⟩
  filter_upwards [hLimit (eventually_gt_nhds (half_lt_self hHx))] with n hn
  exact (ENNReal.ofReal_le_ofReal hn.le).trans (hUpper n)

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M]
    (α c : ℝ) (hα : 1 < α) (hc : 0 < c)
    (hChar : ∀ θ : ℝ, charFun M θ = (((1+c*|θ|^α)⁻¹:ℝ):ℂ)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ioo (-ε) ε, ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in atTop, ENNReal.ofReal δ ≤ ENNReal.ofReal ((2:ℝ)^(n+1)) *
        M (Icc (x-((2:ℝ)^(n+1))⁻¹) (x+((2:ℝ)^(n+1))⁻¹)) := by
  apply positiveRealFourierGivesLocalMassNearZeroV1 M
  · intro θ
    rw [hChar θ,Complex.ofReal_re]
    exact inv_pos.mpr (zero_lt_one.trans_le (le_add_of_nonneg_right
      (mul_nonneg hc.le (Real.rpow_nonneg (abs_nonneg _) _))))
  · intro θ
    rw [hChar θ,Complex.ofReal_im]
  · apply (symmetricStableRateOneResolventFourierIntegrableV1 α c hα hc).congr
    apply Eventually.of_forall
    intro θ
    change ((1:ℂ)/(1+((c*|θ|^α:ℝ):ℂ))).re = (charFun M θ).re
    rw [hChar θ,one_div,← Complex.ofReal_one,← Complex.ofReal_add,← Complex.ofReal_inv]
