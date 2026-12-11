-- Prove2me | solution 1 for Helfgott.norm_fourier_etaU_le_book
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T03:40:55.118184+00:00
-- url     : https://prove2.me/submissions/406a3eb0-b32b-4b79-8fd0-ce7a8990b6be

import Definitions.hex_d5.hex_b1.Def_Helfgott_etaU
import Theorems.hex_ac.hex_c2.Thm_Helfgott_eta2_fourier_bound_c0_book

open MeasureTheory Filter FourierTransform
open scoped BigOperators Classical Topology FourierTransform

namespace Helfgott

private lemma eta2_nonneg_u (r : ℝ) : 0 ≤ etaTwo r := by
  unfold etaTwo
  split_ifs <;> positivity

private lemma eta2_le_three_u (r : ℝ) : etaTwo r ≤ 3 := by
  unfold etaTwo
  have := Real.log_two_lt_d9
  split_ifs
  · have : max (Real.log 2 - |Real.log (2 * r)|) 0 ≤ Real.log 2 :=
      max_le (by linarith [abs_nonneg (Real.log (2 * r))]) (Real.log_nonneg (by norm_num))
    linarith
  · norm_num

private lemma eta2_eq_zero_u {r : ℝ} (h : r ∉ Set.Ioo (1 / 4 : ℝ) 1) : etaTwo r = 0 := by
  unfold etaTwo
  split_ifs with hr
  · simp only [Set.mem_Ioo, not_and_or, not_lt] at h
    rw [max_eq_right, mul_zero]
    rw [sub_nonpos]
    rcases h with h | h
    · rw [abs_of_nonpos (Real.log_nonpos (by positivity) (by linarith))]
      have : Real.log (2 * r) ≤ Real.log (1 / 2) := Real.log_le_log (by positivity) (by linarith)
      rw [one_div, Real.log_inv] at this
      linarith
    · rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      exact Real.log_le_log (by norm_num) (by linarith)
  · rfl

private lemma etaTwo_eq_tg_eta2 : etaTwo = TernaryGoldbach.Helfgott.eta2 := by
  funext r
  unfold etaTwo TernaryGoldbach.Helfgott.eta2
  rfl

private lemma eta2_measurable_u : Measurable etaTwo := by
  unfold etaTwo
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
  · fun_prop
  · exact measurable_const

private lemma phi_measurable_u : Measurable phi := by
  unfold phi
  fun_prop

private lemma phi_eq_u (w : ℝ) :
    phi w = w ^ 2 * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
  unfold phi
  congr 2
  ring

private lemma phi_div_eq_u (w : ℝ) (hw : w ≠ 0) :
    phi w / w = w * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
  rw [phi_eq_u, div_eq_iff hw]
  ring

private lemma phi_le_gaussian_u {w : ℝ} (hw : 0 < w) :
    phi w ≤ w * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := by
  have hA0 : 0 ≤ w * Real.exp (-(1 / 4 : ℝ) * w ^ 2) := by positivity
  have hwle : w ≤ Real.exp (w ^ 2 / 4) := by
    have h := Real.add_one_le_exp (w ^ 2 / 4)
    nlinarith [sq_nonneg (w - 2)]
  have hneg : Real.exp (-(1 / 4 : ℝ) * w ^ 2) = (Real.exp (w ^ 2 / 4))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  have hA : w * Real.exp (-(1 / 4 : ℝ) * w ^ 2) ≤ 1 := by
    rw [hneg, mul_inv_le_iff₀ (Real.exp_pos _)]
    simpa using hwle
  have hsplit : -(1 / 2 : ℝ) * w ^ 2 =
      (-(1 / 4 : ℝ) * w ^ 2) + (-(1 / 4 : ℝ) * w ^ 2) := by ring
  have hphi : phi w = (w * Real.exp (-(1 / 4 : ℝ) * w ^ 2)) ^ 2 := by
    rw [phi_eq_u, hsplit, Real.exp_add]
    ring
  rw [hphi]
  nlinarith [mul_le_mul_of_nonneg_left hA hA0]

private lemma phi_integrableOn_Ioi_u : IntegrableOn phi (Set.Ioi (0 : ℝ)) := by
  have hg : Integrable (fun w : ℝ => w * Real.exp (-(1 / 4 : ℝ) * w ^ 2)) :=
    integrable_mul_exp_neg_mul_sq (b := 1 / 4) (by norm_num)
  refine Integrable.mono' (μ := volume.restrict (Set.Ioi 0)) hg.integrableOn ?_ ?_
  · exact phi_measurable_u.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold phi; positivity)]
    exact phi_le_gaussian_u hw

private def supportStripU : Set (ℝ × ℝ) :=
  {p | (p.1 / 4 < p.2 ∧ p.2 < p.1) ∨ (p.1 < p.2 ∧ p.2 < p.1 / 4)}

private lemma supportStripU_measurable : MeasurableSet supportStripU := by
  unfold supportStripU
  measurability

private lemma mem_supportStripU_of_etaTwo_ne_zero {w u : ℝ} (h : etaTwo (u / w) ≠ 0) :
    (w, u) ∈ supportStripU := by
  have hr : u / w ∈ Set.Ioo (1 / 4 : ℝ) 1 := by
    by_contra hn
    exact h (eta2_eq_zero_u hn)
  rcases lt_trichotomy w 0 with hw | rfl | hw
  · right
    refine ⟨by simpa using (div_lt_iff_of_neg hw).1 hr.2, ?_⟩
    have h1 := (lt_div_iff_of_neg hw).1 hr.1
    nlinarith
  · norm_num [etaTwo] at h
  · left
    refine ⟨?_, by simpa using (div_lt_iff₀ hw).1 hr.2⟩
    have h1 := (lt_div_iff₀ hw).1 hr.1
    nlinarith

private noncomputable def fourPhaseU (t u : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * (-(t * u)) : ℝ) * Complex.I)

private lemma fourPhaseU_norm (t u : ℝ) : ‖fourPhaseU t u‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma fourPhaseU_measurable (t : ℝ) : Measurable (fourPhaseU t) := by
  unfold fourPhaseU
  fun_prop

private noncomputable def convIntegrandU (t w u : ℝ) : ℂ :=
  ((etaTwo (u / w) * phi w / w : ℝ) : ℂ) * fourPhaseU t u

private noncomputable def supportEnvelopeU (p : ℝ × ℝ) : ℝ :=
  supportStripU.indicator (fun p => 3 * |phi p.1 / p.1|) p

private lemma supportEnvelopeU_nonneg (p : ℝ × ℝ) : 0 ≤ supportEnvelopeU p := by
  unfold supportEnvelopeU
  by_cases hp : p ∈ supportStripU
  · rw [Set.indicator_of_mem hp]
    exact mul_nonneg (by norm_num) (abs_nonneg _)
  · rw [Set.indicator_of_notMem hp]

private lemma norm_convIntegrandU_le_envelope (t w u : ℝ) :
    ‖convIntegrandU t w u‖ ≤ supportEnvelopeU (w, u) := by
  have hA : 0 ≤ etaTwo (u / w) := eta2_nonneg_u _
  have hphi : 0 ≤ phi w := by unfold phi; positivity
  have hnormA : ‖((etaTwo (u / w) * phi w / w : ℝ) : ℂ)‖ =
      etaTwo (u / w) * |phi w / w| := by
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg hA, abs_of_nonneg hphi]
    ring
  rw [convIntegrandU, Complex.norm_mul, fourPhaseU_norm, mul_one, hnormA]
  by_cases hp : (w, u) ∈ supportStripU
  · rw [supportEnvelopeU, Set.indicator_of_mem hp]
    exact mul_le_mul_of_nonneg_right (eta2_le_three_u _) (abs_nonneg _)
  · have hzero : etaTwo (u / w) = 0 := by
      by_contra hne
      exact hp (mem_supportStripU_of_etaTwo_ne_zero hne)
    simp only [hzero, zero_mul]
    exact supportEnvelopeU_nonneg _

private lemma supportEnvelopeU_measurable : Measurable supportEnvelopeU := by
  have h : Measurable (fun p : ℝ × ℝ => 3 * |phi p.1 / p.1|) :=
    measurable_const.mul (((phi_measurable_u.comp measurable_fst).div measurable_fst).abs)
  exact h.indicator supportStripU_measurable

private lemma convIntegrandU_uncurry_measurable (t : ℝ) :
    Measurable (fun p : ℝ × ℝ => convIntegrandU t p.1 p.2) := by
  have hreal : Measurable (fun p : ℝ × ℝ => etaTwo (p.2 / p.1) * phi p.1 / p.1) :=
    ((eta2_measurable_u.comp (measurable_snd.div measurable_fst)).mul
      (phi_measurable_u.comp measurable_fst)).div measurable_fst
  have hc : Measurable (fun p : ℝ × ℝ =>
      ((etaTwo (p.2 / p.1) * phi p.1 / p.1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hreal
  exact hc.mul ((fourPhaseU_measurable t).comp measurable_snd)

private lemma supportEnvelopeU_section_integrable {w : ℝ} (hw : 0 < w) :
    Integrable (fun u : ℝ => supportEnvelopeU (w, u)) := by
  have heq : (fun u : ℝ => supportEnvelopeU (w, u)) =
      (Set.Ioo (w / 4) w).indicator (fun _ => 3 * |phi w / w|) := by
    funext u
    by_cases hu : u ∈ Set.Ioo (w / 4) w
    · have hp : (w, u) ∈ supportStripU := Or.inl hu
      rw [supportEnvelopeU, Set.indicator_of_mem hp, Set.indicator_of_mem hu]
    · have hp : (w, u) ∉ supportStripU := by
        intro h
        rcases h with h | h
        · exact hu ⟨h.1, h.2⟩
        · nlinarith
      rw [supportEnvelopeU, Set.indicator_of_notMem hp, Set.indicator_of_notMem hu]
  rw [heq, integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

private lemma supportEnvelopeU_inner_integral {w : ℝ} (hw : 0 < w) :
    ∫ u : ℝ, ‖supportEnvelopeU (w, u)‖ = (9 / 4 : ℝ) * phi w := by
  have heq : (fun u : ℝ => ‖supportEnvelopeU (w, u)‖) =
      (Set.Ioo (w / 4) w).indicator (fun _ => 3 * |phi w / w|) := by
    funext u
    rw [Real.norm_eq_abs, abs_of_nonneg (supportEnvelopeU_nonneg _)]
    by_cases hu : u ∈ Set.Ioo (w / 4) w
    · have hp : (w, u) ∈ supportStripU := Or.inl hu
      rw [supportEnvelopeU, Set.indicator_of_mem hp, Set.indicator_of_mem hu]
    · have hp : (w, u) ∉ supportStripU := by
        intro h
        rcases h with h | h
        · exact hu ⟨h.1, h.2⟩
        · nlinarith
      rw [supportEnvelopeU, Set.indicator_of_notMem hp, Set.indicator_of_notMem hu]
  rw [heq, integral_indicator measurableSet_Ioo, setIntegral_const,
    Real.volume_real_Ioo_of_le (by linarith), smul_eq_mul]
  have habs : |phi w / w| = phi w / w :=
    abs_of_nonneg (div_nonneg (by unfold phi; positivity) hw.le)
  rw [habs]
  field_simp [hw.ne']
  ring

private lemma supportEnvelopeU_prod_integrable :
    Integrable supportEnvelopeU
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  have hmeas : AEStronglyMeasurable supportEnvelopeU (ν.prod volume) :=
    supportEnvelopeU_measurable.aestronglyMeasurable
  apply (integrable_prod_iff hmeas).2
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact supportEnvelopeU_section_integrable hw
  · have heq : (fun w : ℝ => ∫ u : ℝ, ‖supportEnvelopeU (w, u)‖) =ᵐ[ν]
        fun w => (9 / 4 : ℝ) * phi w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
      exact supportEnvelopeU_inner_integral hw
    exact (phi_integrableOn_Ioi_u.const_mul (9 / 4)).congr heq.symm

private lemma convIntegrandU_prod_integrable (t : ℝ) :
    Integrable (fun p : ℝ × ℝ => convIntegrandU t p.1 p.2)
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  refine supportEnvelopeU_prod_integrable.mono
    (convIntegrandU_uncurry_measurable t).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (supportEnvelopeU_nonneg p)]
  exact norm_convIntegrandU_le_envelope t p.1 p.2

private lemma fourier_etaU_eq_integral_u (t : ℝ) :
    𝓕 (fun u => (etaU u : ℂ)) t =
      ∫ u : ℝ, (etaU u : ℂ) * fourPhaseU t u := by
  rw [Real.fourier_eq]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with u
  simp only [Real.inner_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
    fourPhaseU]
  rw [mul_comm (Complex.exp (↑(2 * Real.pi * -(u * t)) * Complex.I)) (etaU u : ℂ)]
  apply congrArg (fun z : ℂ => (etaU u : ℂ) * z)
  apply congrArg Complex.exp
  push_cast
  ring

private noncomputable def etaTwoScaledFourierU (t w : ℝ) : ℂ :=
  ∫ u : ℝ, (etaTwo (u / w) : ℂ) * fourPhaseU t u

private lemma etaTwoScaledFourierU_eq_fourier {t w : ℝ} (hw : 0 < w) :
    etaTwoScaledFourierU t w =
      w • 𝓕 (fun v => (TernaryGoldbach.Helfgott.eta2 v : ℂ)) (w * t) := by
  have hscale := MeasureTheory.Measure.integral_comp_mul_left
    (fun u : ℝ => (etaTwo (u / w) : ℂ) * fourPhaseU t u) w
  have habsw : |w⁻¹| = w⁻¹ := abs_of_pos (inv_pos.mpr hw)
  rw [habsw] at hscale
  have h1 : ∫ v : ℝ, (etaTwo ((w * v) / w) : ℂ) * fourPhaseU t (w * v) =
      w⁻¹ • etaTwoScaledFourierU t w := by
    simpa [etaTwoScaledFourierU] using hscale
  have h2 : ∫ v : ℝ, (etaTwo ((w * v) / w) : ℂ) * fourPhaseU t (w * v) =
      𝓕 (fun v => (TernaryGoldbach.Helfgott.eta2 v : ℂ)) (w * t) := by
    rw [Real.fourier_eq]
    apply MeasureTheory.integral_congr_ae
    filter_upwards with v
    rw [mul_div_cancel_left₀ v hw.ne', etaTwo_eq_tg_eta2]
    simp only [Real.inner_apply, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul,
      fourPhaseU]
    rw [mul_comm]
    apply congrArg (fun z : ℂ => z * (TernaryGoldbach.Helfgott.eta2 v : ℂ))
    apply congrArg Complex.exp
    push_cast
    ring
  rw [h2] at h1
  rw [h1]
  simp [hw.ne']

private lemma norm_etaTwoScaledFourierU_le {t w : ℝ} (ht : t ≠ 0) (hw : 0 < w) :
    ‖etaTwoScaledFourierU t w‖ ≤ 31.521 / ((2 * Real.pi * t) ^ 2 * w) := by
  rw [etaTwoScaledFourierU_eq_fourier hw, norm_smul, Real.norm_eq_abs, abs_of_pos hw]
  have hb6 := Helfgott.eta2_fourier_bound_c0_book (w * t)
  have hden_pos : 0 < (2 * Real.pi * (w * t)) ^ 2 :=
    sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (mul_ne_zero hw.ne' ht))
  have hf_le : ‖𝓕 (fun v => (TernaryGoldbach.Helfgott.eta2 v : ℂ)) (w * t)‖ ≤
      31.521 / (2 * Real.pi * (w * t)) ^ 2 := by
    rw [le_div_iff₀ hden_pos, mul_comm]
    exact hb6
  calc w * ‖𝓕 (fun v => (TernaryGoldbach.Helfgott.eta2 v : ℂ)) (w * t)‖
      ≤ w * (31.521 / (2 * Real.pi * (w * t)) ^ 2) :=
        mul_le_mul_of_nonneg_left hf_le hw.le
    _ = 31.521 / ((2 * Real.pi * t) ^ 2 * w) := by
        field_simp [Real.pi_ne_zero, ht, hw.ne']

private lemma convIntegrandU_inner_eq (t u : ℝ) :
    (∫ w : ℝ in Set.Ioi (0 : ℝ), convIntegrandU t w u) =
      (etaU u : ℂ) * fourPhaseU t u := by
  have h := MeasureTheory.integral_mul_const
    (μ := volume.restrict (Set.Ioi (0 : ℝ))) (fourPhaseU t u)
    (fun w : ℝ => (etaTwo (u / w) * phi w / w : ℝ) : ℝ → ℂ)
  change (∫ w : ℝ in Set.Ioi (0 : ℝ),
    ((etaTwo (u / w) * phi w / w : ℝ) : ℂ) * fourPhaseU t u) = _
  rw [h]
  congr 1
  exact integral_ofReal

private lemma convIntegrandU_section_eq (t w : ℝ) :
    (∫ u : ℝ, convIntegrandU t w u) =
      ((phi w / w : ℝ) : ℂ) * etaTwoScaledFourierU t w := by
  have hpoint : ∀ u, convIntegrandU t w u =
      ((phi w / w : ℝ) : ℂ) * ((etaTwo (u / w) : ℂ) * fourPhaseU t u) := by
    intro u
    unfold convIntegrandU
    push_cast
    ring
  calc ∫ u : ℝ, convIntegrandU t w u
      = ∫ u : ℝ, ((phi w / w : ℝ) : ℂ) *
          ((etaTwo (u / w) : ℂ) * fourPhaseU t u) := by
        apply MeasureTheory.integral_congr_ae
        filter_upwards with u
        exact hpoint u
    _ = ((phi w / w : ℝ) : ℂ) * etaTwoScaledFourierU t w := by
        rw [MeasureTheory.integral_const_mul]
        rfl

private lemma norm_convIntegrandU_section_le {t w : ℝ} (ht : t ≠ 0) (hw : 0 < w) :
    ‖∫ u : ℝ, convIntegrandU t w u‖ ≤
      (31.521 / (2 * Real.pi * t) ^ 2) * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
  rw [convIntegrandU_section_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hphi : 0 ≤ phi w := by unfold phi; positivity
  have habs : |phi w / w| = phi w / w :=
    abs_of_nonneg (div_nonneg hphi hw.le)
  rw [habs, phi_div_eq_u w hw.ne']
  have hpos : 0 ≤ w * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by positivity
  calc (w * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) * ‖etaTwoScaledFourierU t w‖
      ≤ (w * Real.exp (-(1 / 2 : ℝ) * w ^ 2)) * (31.521 / ((2 * Real.pi * t) ^ 2 * w)) :=
        mul_le_mul_of_nonneg_left (norm_etaTwoScaledFourierU_le ht hw) hpos
    _ = (31.521 / (2 * Real.pi * t) ^ 2) * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
        field_simp [Real.pi_ne_zero, ht, hw.ne']

theorem norm_fourier_etaU_le_book_proof {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 (fun u => (etaU u : ℂ)) t‖ ≤
      31.521 * (√(Real.pi / (1 / 2)) / 2) / (2 * Real.pi * t) ^ 2 := by
  let ν := volume.restrict (Set.Ioi (0 : ℝ))
  let C : ℝ := 31.521 / (2 * Real.pi * t) ^ 2
  let g : ℝ → ℂ := fun w => ∫ u : ℝ, convIntegrandU t w u
  have hprod : Integrable (Function.uncurry fun w u => convIntegrandU t w u)
      (ν.prod volume) := convIntegrandU_prod_integrable t
  have hswap := MeasureTheory.integral_integral_swap hprod
  have hFourierIter :
      𝓕 (fun u => (etaU u : ℂ)) t = ∫ w : ℝ in Set.Ioi (0 : ℝ), g w := by
    rw [fourier_etaU_eq_integral_u]
    have hinner : (fun u : ℝ => (etaU u : ℂ) * fourPhaseU t u) =
        fun u : ℝ => ∫ w : ℝ in Set.Ioi (0 : ℝ), convIntegrandU t w u := by
      funext u
      exact (convIntegrandU_inner_eq t u).symm
    rw [hinner]
    exact hswap.symm
  rw [hFourierIter]
  have hgint : IntegrableOn
      (fun w : ℝ => C * Real.exp (-(1 / 2 : ℝ) * w ^ 2))
      (Set.Ioi (0 : ℝ)) :=
    (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).integrableOn.const_mul C
  have hbound : ∀ᵐ w ∂ν, ‖g w‖ ≤ C * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    exact norm_convIntegrandU_section_le ht hw
  have hnorm := norm_integral_le_of_norm_le (μ := ν) hgint hbound
  calc ‖∫ w : ℝ in Set.Ioi (0 : ℝ), g w‖
      ≤ ∫ w : ℝ in Set.Ioi (0 : ℝ), C * Real.exp (-(1 / 2 : ℝ) * w ^ 2) := hnorm
    _ = C * ∫ w : ℝ in Set.Ioi (0 : ℝ), Real.exp (-(1 / 2 : ℝ) * w ^ 2) := by
        rw [MeasureTheory.integral_const_mul]
    _ = C * (√(Real.pi / (1 / 2)) / 2) := by
        rw [integral_gaussian_Ioi (1 / 2 : ℝ)]
    _ = 31.521 * (√(Real.pi / (1 / 2)) / 2) / (2 * Real.pi * t) ^ 2 := by
        dsimp [C]
        ring

end Helfgott

open Helfgott

theorem solution {t : ℝ} (ht : t ≠ 0) :
    ‖𝓕 (fun u => (etaU u : ℂ)) t‖ ≤
      31.521 * (√(Real.pi / (1 / 2)) / 2) / (2 * Real.pi * t) ^ 2 :=
  Helfgott.norm_fourier_etaU_le_book_proof ht
