-- Prove2me | solution 1 for NonlinearICAAux.logistic_optimum_is_log_ratio
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:58:55.867128+00:00
-- url     : https://prove2.me/submissions/e6e62c35-3d7e-45dd-b4aa-26d5fdee5dfb

import Mathlib
import Definitions.hex_79.hex_2f.Def_NonlinearICAAux_Basic

open MeasureTheory
open scoped ENNReal

namespace NonlinearICAAux

theorem _root_.solution {n m : ℕ} (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
    (q : Fin n → ℝ → (Fin m → ℝ) → ℝ) (f : (Fin n → ℝ) ≃ (Fin n → ℝ))
    (hM : IsAuxICAModel μ q f) :
    Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) => logRatio μ q f p.1 p.2) ∧
    (∀ r : (Fin n → ℝ) × (Fin m → ℝ) → ℝ, Measurable r →
      logisticLoss μ q f (fun p => logRatio μ q f p.1 p.2) ≤ logisticLoss μ q f r) ∧
    (∀ r : (Fin n → ℝ) × (Fin m → ℝ) → ℝ, Measurable r →
      (∀ r' : (Fin n → ℝ) × (Fin m → ℝ) → ℝ, Measurable r' →
        logisticLoss μ q f r ≤ logisticLoss μ q f r') →
      r =ᵐ[(volume : Measure (Fin n → ℝ)).prod μ] fun p => logRatio μ q f p.1 p.2) := by
  have hjac : ∀ x, absJacDet f.symm x ≠ 0 := by
    intro x
    have hf : DifferentiableAt ℝ f (f.symm x) := (hM.1.1.differentiable (by simp)).differentiableAt
    have hfs : DifferentiableAt ℝ f.symm x := (hM.1.2.differentiable (by simp)).differentiableAt
    have hcomp : fderiv ℝ (f ∘ f.symm) x = (fderiv ℝ f (f.symm x)).comp (fderiv ℝ f.symm x) :=
      fderiv_comp x hf hfs
    have hid : (f : (Fin n → ℝ) → (Fin n → ℝ)) ∘ f.symm = id := funext f.apply_symm_apply
    rw [hid, fderiv_id] at hcomp
    have hdet := congr_arg (fun L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) =>
      LinearMap.det (L : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) hcomp
    change LinearMap.det LinearMap.id = LinearMap.det
      ((fderiv ℝ f (f.symm x) : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)).comp
        (fderiv ℝ f.symm x : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))) at hdet
    rw [LinearMap.det_id, LinearMap.det_comp] at hdet
    rw [absJacDet, abs_ne_zero]
    intro h0
    rw [h0, mul_zero] at hdet
    exact one_ne_zero hdet
  have hmarg : ∀ s, margDensityS μ q s ≠ 0 := by
    intro s
    have hpos : 0 < margDensityS μ q s := by
      rw [margDensityS,
        integral_pos_iff_support_of_nonneg (fun u => Real.exp_nonneg _) (hM.2.2.2 s)]
      have hsupp : Function.support (fun u => Real.exp (condLogDensityS q s u)) = Set.univ :=
        Set.eq_univ_of_forall (fun u => Real.exp_ne_zero _)
      rw [hsupp, measure_univ]
      exact zero_lt_one
    exact ne_of_gt hpos
  have hlr (x : Fin n → ℝ) (u : Fin m → ℝ) : logRatio μ q f x u =
      condLogDensityS q (f.symm x) u - Real.log (margDensityS μ q (f.symm x)) := by
    unfold logRatio condDensityX margDensityX
    rw [Real.log_mul (Real.exp_ne_zero _) (hjac x), Real.log_exp,
      Real.log_mul (hmarg _) (hjac x)]
    ring
  have hc : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) => condLogDensityS q p.1 p.2) := by
    unfold condLogDensityS
    exact Finset.measurable_sum _ fun i _ => (hM.2.1 i).comp (f := fun p : (Fin n → ℝ) × (Fin m → ℝ) => (p.1 i, p.2))
      (((measurable_pi_apply i).comp (measurable_fst (β := Fin m → ℝ))).prodMk measurable_snd)
  have hm : Measurable (margDensityS μ q) := hc.exp.stronglyMeasurable.integral_prod_right'.measurable
  have hg : Measurable (fun p : (Fin n → ℝ) × (Fin m → ℝ) => f.symm p.1) := hM.1.2.continuous.measurable.comp (measurable_fst (β := Fin m → ℝ))
  let ℓ (a b t : ℝ) := (a + b) * Real.log (1 + Real.exp t) - a*t
  have hscore (a b t : ℝ) : Real.log (1 + Real.exp (-t))*a + Real.log (1 + Real.exp t)*b = ℓ a b t := by
    have he : 1 + Real.exp (-t) = (1 + Real.exp t) / Real.exp t := by
      rw [Real.exp_neg]; field_simp; ring
    rw [he, Real.log_div (by positivity) (Real.exp_ne_zero _), Real.log_exp]
    dsimp [ℓ]; ring
  have hmin (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (t : ℝ)
      (ht : t ≠ Real.log a - Real.log b) :
      ℓ a b (Real.log a - Real.log b) < ℓ a b t := by
    let c := Real.log a - Real.log b
    have he : Real.exp c = a/b := by simp [c, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
    have hd (x : ℝ) : HasDerivAt (ℓ a b) ((b*Real.exp x-a)/(1+Real.exp x)) x := by
      have H := (((Real.hasDerivAt_exp x).const_add 1).log (by positivity)).const_mul (a+b)
      convert H.sub ((hasDerivAt_id x).const_mul a) using 1 <;> first | rfl | (field_simp; ring)
    have hcont : Continuous (ℓ a b) := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    rcases lt_or_gt_of_ne ht with h | h
    · have H : StrictAntiOn (ℓ a b) (Set.Iic c) := by
        apply strictAntiOn_of_deriv_neg (convex_Iic _) hcont.continuousOn
        intro x hx
        rw [interior_Iic] at hx
        have he' := Real.exp_lt_exp.mpr (show x < c from hx)
        rw [he, lt_div_iff₀ hb] at he'
        rw [(hd x).deriv]
        exact div_neg_of_neg_of_pos (by linarith) (by positivity)
      exact H (show t ≤ c from h.le) (show c ≤ c from le_rfl) h
    · have H : StrictMonoOn (ℓ a b) (Set.Ici c) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici _) hcont.continuousOn
        intro x hx
        rw [interior_Ici] at hx
        have he' := Real.exp_lt_exp.mpr (show c < x from hx)
        rw [he, div_lt_iff₀ hb] at he'
        rw [(hd x).deriv]
        exact div_pos (by linarith) (by positivity)
      exact H (show c ≤ c from le_rfl) (show c ≤ t from h.le) h
  constructor
  · simp only [hlr]
    exact (hc.comp (hg.prodMk measurable_snd)).sub ((hm.comp hg).log)
  · let a := fun p : (Fin n → ℝ) × (Fin m → ℝ) => condDensityX q f p.1 p.2
    let b := fun p : (Fin n → ℝ) × (Fin m → ℝ) => margDensityX μ q f p.1
    let c := fun p : (Fin n → ℝ) × (Fin m → ℝ) => logRatio μ q f p.1 p.2
    have ha p : 0 < a p := mul_pos (Real.exp_pos _) (lt_of_le_of_ne (abs_nonneg _) (hjac _).symm)
    have hb p : 0 < b p := mul_pos
      (lt_of_le_of_ne (integral_nonneg fun _ => Real.exp_nonneg _) (hmarg _).symm)
      (lt_of_le_of_ne (abs_nonneg _) (hjac _).symm)
    let I := fun p t => ENNReal.ofReal (Real.log (1 + Real.exp (-t)) * a p) +
      ENNReal.ofReal (Real.log (1 + Real.exp t) * b p)
    have hI p t : I p t = ENNReal.ofReal (ℓ (a p) (b p) t) := by
      dsimp [I]
      rw [← ENNReal.ofReal_add (mul_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-t)])) (ha p).le)
        (mul_nonneg (Real.log_nonneg (by linarith [Real.exp_pos t])) (hb p).le), hscore]
    have hle p t : I p (c p) ≤ I p t := by
      by_cases h : t = c p
      · rw [h]
      rw [hI, hI]
      exact ENNReal.ofReal_le_ofReal (hmin _ _ (ha p) (hb p) t h).le
    constructor
    · intro r _
      exact lintegral_mono fun p => hle p (r p)
    · intro r hr hopt
      let ρ := (volume : Measure (Fin n → ℝ)).prod μ
      have hjm : Measurable (absJacDet f.symm) :=
        (ContinuousLinearMap.continuous_det.comp (hM.1.2.continuous_fderiv (by decide))).abs.measurable
      have ham : Measurable a := ((hc.comp (hg.prodMk measurable_snd)).exp).mul (hjm.comp measurable_fst)
      have hbm : Measurable b := (hm.comp hg).mul (hjm.comp measurable_fst)
      have hcm : Measurable c := ham.log.sub hbm.log
      have hIm (r' : _ → ℝ) (hr' : Measurable r') : Measurable fun p => I p (r' p) := by
        dsimp [I]
        fun_prop
      have massA : ∫⁻ p, ENNReal.ofReal (a p) ∂ρ = 1 := by
        rw [lintegral_prod_symm _ (ham.ennreal_ofReal.aemeasurable)]
        have hinner (u : Fin m → ℝ) : ∫⁻ x, ENNReal.ofReal (a (x,u)) = 1 := by
          have H := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
            (fun x _ => ((hM.1.2.differentiable (by decide) x).hasFDerivAt.hasFDerivWithinAt))
            f.symm.injective.injOn (fun s => ENNReal.ofReal (Real.exp (condLogDensityS q s u)))
          rw [Set.image_univ, f.symm.surjective.range_eq, Measure.restrict_univ,
            ← ofReal_integral_eq_lintegral_ofReal (hM.2.2.1 u).1
              (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _), (hM.2.2.1 u).2] at H
          simpa [a, condDensityX, absJacDet, ENNReal.ofReal_mul (Real.exp_nonneg _), mul_comm] using H.symm
        simp [hinner]
      have massB : ∫⁻ p, ENNReal.ofReal (b p) ∂ρ = 1 := by
        rw [lintegral_prod _ (hbm.ennreal_ofReal.aemeasurable)]
        simp only [b, lintegral_const, measure_univ, mul_one]
        rw [← massA, lintegral_prod _ (ham.ennreal_ofReal.aemeasurable)]
        congr 1
        funext x
        simp only [a, condDensityX, margDensityX, margDensityS,
          ENNReal.ofReal_mul (Real.exp_nonneg _),
          ENNReal.ofReal_mul (integral_nonneg fun _ => Real.exp_nonneg _),
          ofReal_integral_eq_lintegral_ofReal (hM.2.2.2 _) (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      have hfin : (∫⁻ p, I p (c p) ∂ρ) ≠ ⊤ := by
        apply ne_of_lt
        apply lt_of_le_of_lt (lintegral_mono fun p => hle p 0)
        simp only [I, neg_zero, Real.exp_zero, show (1:ℝ) + 1 = 2 by norm_num]
        let K := ENNReal.ofReal (Real.log 2)
        simp only [ENNReal.ofReal_mul (show 0 ≤ Real.log 2 by positivity)]
        rw [lintegral_add_left (f := fun p => K * ENNReal.ofReal (a p)) (measurable_const.mul ham.ennreal_ofReal) (fun p => K * ENNReal.ofReal (b p)),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          massA, massB]
        simp
      have hequal := ae_eq_of_ae_le_of_lintegral_le (μ := ρ)
        (Filter.Eventually.of_forall fun p => hle p (r p)) hfin (hIm r hr).aemeasurable (hopt c hcm)
      filter_upwards [hequal] with p hp
      by_contra hn
      have hlt := hmin _ _ (ha p) (hb p) (r p) hn
      rw [hI, hI] at hp
      have hnn : 0 ≤ ℓ (a p) (b p) (c p) := by
        rw [← hscore]
        exact add_nonneg (mul_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (-c p)])) (ha p).le)
          (mul_nonneg (Real.log_nonneg (by linarith [Real.exp_pos (c p)])) (hb p).le)
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hnn).2 hlt |>.ne hp

end NonlinearICAAux
