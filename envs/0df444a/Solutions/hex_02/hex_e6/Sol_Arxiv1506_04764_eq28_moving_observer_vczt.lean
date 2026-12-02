-- Prove2me | solution 1 for Arxiv1506_04764.eq28_moving_observer_vczt
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T18:24:13.881148+00:00
-- url     : https://prove2.me/submissions/3c6cfd05-4b08-4ca2-90e1-b56c392eadec

import Mathlib
import Definitions.hex_87.hex_bc.Def_Arxiv1506_04764_Basic

open MeasureTheory Complex Arxiv1506_04764

private lemma continuous_len : Continuous len := by
  unfold len
  apply Real.continuous_sqrt.comp
  have : (fun x : V3 => dotProduct x x) = fun x => ∑ i : Fin 3, x i * x i := by
    funext x; rfl
  rw [this]
  fun_prop

private lemma measurable_unitVec : Measurable unitVec := by
  unfold unitVec
  exact (continuous_len.measurable.inv).smul measurable_id

private lemma measurable_tauEq28 (c : ℝ) (r1 r2 : V3) (dt : ℝ) :
    Measurable (fun r'' : V3 => tauEq28 c r1 r2 r'' dt) := by
  unfold tauEq28
  have hdot : Measurable (fun r'' : V3 => dotProduct (r2 - r1) (unitVec (r1 - r''))) := by
    have : (fun r'' : V3 => dotProduct (r2 - r1) (unitVec (r1 - r''))) =
        fun r'' => ∑ i : Fin 3, (r2 - r1) i * unitVec (r1 - r'') i := by
      funext r''; rfl
    rw [this]
    refine Finset.measurable_sum _ fun i _ => ?_
    exact measurable_const.mul ((measurable_pi_apply i).comp (measurable_unitVec.comp (measurable_const.sub measurable_id)))
  exact measurable_const.add (hdot.div_const c)

private lemma integral_exp_I_band (omega0 b tau : ℝ) (hb : 0 < b) :
    ∫ omega : ℝ in Set.Icc (omega0 - b / 2) (omega0 + b / 2),
        Complex.exp (I * (omega : ℂ) * (tau : ℂ)) =
      (b : ℂ) * Complex.exp (I * ((omega0 * tau : ℝ) : ℂ)) *
        ((Real.sinc (b / 2 * tau) : ℝ) : ℂ) := by
  have hle : omega0 - b / 2 ≤ omega0 + b / 2 := by linarith
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle]
  by_cases htau : tau = 0
  · subst htau
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Real.sinc_zero,
      Complex.ofReal_one, mul_one, intervalIntegral.integral_const, Complex.real_smul]
    have hsub : omega0 + b / 2 - (omega0 - b / 2) = b := by ring
    rw [hsub]
  · have htauC : (I * (tau : ℂ)) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr htau)
    have hderiv : ∀ x ∈ Set.uIcc (omega0 - b / 2) (omega0 + b / 2),
        HasDerivAt (fun omega : ℝ => Complex.exp (I * (omega : ℂ) * (tau : ℂ)) / (I * (tau : ℂ)))
          (Complex.exp (I * (x : ℂ) * (tau : ℂ))) x := by
      intro x _
      have h1 : HasDerivAt (fun omega : ℝ => (omega : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun omega : ℝ => I * (omega : ℂ) * (tau : ℂ)) (I * (tau : ℂ)) x := by
        have := (h1.const_mul I).mul_const (tau : ℂ)
        simpa using this
      have h3 := h2.cexp
      have h4 := h3.div_const (I * (tau : ℂ))
      rwa [mul_div_cancel_right₀ _ htauC] at h4
    have hcont : IntervalIntegrable (fun omega : ℝ => Complex.exp (I * (omega : ℂ) * (tau : ℂ)))
        volume (omega0 - b / 2) (omega0 + b / 2) := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
    have hbtau : b / 2 * tau ≠ 0 := mul_ne_zero (by positivity) htau
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
    have htauC' : (tau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr htau
    have hexp1 : Complex.exp (I * ((omega0 + b / 2 : ℝ) : ℂ) * (tau : ℂ)) =
        Complex.exp (I * ((omega0 * tau : ℝ) : ℂ)) * Complex.exp (((b / 2 * tau : ℝ) : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp2 : Complex.exp (I * ((omega0 - b / 2 : ℝ) : ℂ) * (tau : ℂ)) =
        Complex.exp (I * ((omega0 * tau : ℝ) : ℂ)) * Complex.exp (-(((b / 2 * tau : ℝ) : ℂ) * I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hsin : Complex.exp (((b / 2 * tau : ℝ) : ℂ) * I) -
        Complex.exp (-(((b / 2 * tau : ℝ) : ℂ) * I)) =
        2 * I * Complex.sin ((b / 2 * tau : ℝ) : ℂ) := by
      rw [Complex.sin]
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hexp1, hexp2, ← sub_div, ← mul_sub, hsin]
    rw [Real.sinc_of_ne_zero hbtau, Complex.ofReal_div, Complex.ofReal_sin]
    push_cast
    field_simp [hI, hbC, htauC']

theorem solution (lc Tc mu0 omega0 b c : ℝ) (S : V3 → ℝ) (r1 r2 : V3) (dt : ℝ)
    (hlc : 0 < lc) (hTc : 0 < Tc) (hmu0 : 0 < mu0) (homega0 : 0 < omega0) (hb : 0 < b)
    (hc : 0 < c) (hS : ∀ r, 0 ≤ S r)
    (hint : Integrable (fun r'' => S r'' / (len (r1 - r'') * len (r2 - r'')))) :
    corrEq27 lc Tc mu0 omega0 c S (rectFilter omega0 b) r1 r2 dt =
      corrEq28 (constK lc b omega0 mu0 Tc) omega0 b c S r1 r2 dt := by
  dsimp only [corrEq27, corrEq28, constK]
  set I_band : Set ℝ := Set.Icc (omega0 - b / 2) (omega0 + b / 2)
  set g : V3 → ℝ := fun r'' => S r'' / (len (r1 - r'') * len (r2 - r''))
  set F : ℝ → V3 → ℂ := fun omega r'' =>
    I_band.indicator (fun _ => (1 : ℂ)) omega *
      (((g r'' : ℝ) : ℂ) * Complex.exp (I * (omega : ℂ) * (tauEq28 c r1 r2 r'' dt : ℂ)))
  have hphase : ∀ (omega : ℝ) (r'' : V3),
      -(I * (omega : ℂ) * (dt : ℂ)) +
        I * ((omega / c : ℝ) : ℂ) * ((dotProduct (r2 - r1) (unitVec (r1 - r'')) : ℝ) : ℂ) =
      I * (omega : ℂ) * (tauEq28 c r1 r2 r'' dt : ℂ) := by
    intro omega r''
    dsimp only [tauEq28]
    push_cast
    ring
  have hrect : ∀ omega : ℝ,
      ((‖rectFilter omega0 b omega‖ ^ 2 : ℝ) : ℂ) = I_band.indicator (fun _ => (1 : ℂ)) omega := by
    intro omega
    dsimp only [rectFilter, I_band]
    by_cases h : omega0 - b / 2 ≤ omega ∧ omega ≤ omega0 + b / 2
    · have hm : omega ∈ Set.Icc (omega0 - b / 2) (omega0 + b / 2) := h
      rw [Set.indicator_of_mem hm, if_pos h]
      simp
    · have hm : omega ∉ Set.Icc (omega0 - b / 2) (omega0 + b / 2) := h
      rw [Set.indicator_of_notMem hm, if_neg h]
      simp
  have h_lhs_eq :
      ∫ omega : ℝ, ((omega0 ^ 2 * ‖rectFilter omega0 b omega‖ ^ 2 : ℝ) : ℂ) *
          ∫ r'', ((g r'' : ℝ) : ℂ) *
            Complex.exp (-(I * (omega : ℂ) * (dt : ℂ)) +
              I * ((omega / c : ℝ) : ℂ) * ((dotProduct (r2 - r1) (unitVec (r1 - r'')) : ℝ) : ℂ)) =
        ((omega0 ^ 2 : ℝ) : ℂ) * ∫ omega : ℝ, ∫ r'', F omega r'' := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun omega => ?_)
    dsimp only
    have hmul : ((omega0 ^ 2 * ‖rectFilter omega0 b omega‖ ^ 2 : ℝ) : ℂ) =
        ((omega0 ^ 2 : ℝ) : ℂ) * I_band.indicator (fun _ => (1 : ℂ)) omega := by
      rw [Complex.ofReal_mul, hrect omega]
    rw [hmul, mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r'' => ?_)
    dsimp only [F]
    rw [hphase omega r'']
  rw [h_lhs_eq]
  have hF_int : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h1 : Integrable (fun omega : ℝ => I_band.indicator (fun _ => (1 : ℝ)) omega) :=
      (integrable_indicator_iff measurableSet_Icc).mpr
        (integrableOn_const (hs := measure_Icc_lt_top.ne))
    have h2 : Integrable (fun r'' : V3 => ‖g r''‖) := hint.norm
    have hdom : Integrable (fun p : ℝ × V3 =>
        I_band.indicator (fun _ => (1 : ℝ)) p.1 * ‖g p.2‖) (volume.prod volume) :=
      h1.mul_prod h2
    have hmeas_ind : AEStronglyMeasurable
        (fun p : ℝ × V3 => I_band.indicator (fun _ => (1 : ℂ)) p.1) (volume.prod volume) :=
      (measurable_const.indicator measurableSet_Icc).comp measurable_fst |>.aestronglyMeasurable
    have hmeas_g : AEStronglyMeasurable (fun p : ℝ × V3 => ((g p.2 : ℝ) : ℂ)) (volume.prod volume) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hint.aestronglyMeasurable).comp_snd
    have hmeas_exp : AEStronglyMeasurable
        (fun p : ℝ × V3 => Complex.exp (I * (p.1 : ℂ) * (tauEq28 c r1 r2 p.2 dt : ℂ)))
        (volume.prod volume) := by
      have hm1 : Measurable (fun p : ℝ × V3 => (p.1 : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp measurable_fst
      have hm2 : Measurable (fun p : ℝ × V3 => (tauEq28 c r1 r2 p.2 dt : ℂ)) :=
        Complex.continuous_ofReal.measurable.comp ((measurable_tauEq28 c r1 r2 dt).comp measurable_snd)
      exact (Complex.continuous_exp.measurable.comp ((measurable_const.mul hm1).mul hm2)).aestronglyMeasurable
    have hmeas_F : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
      hmeas_ind.mul (hmeas_g.mul hmeas_exp)
    refine hdom.mono' hmeas_F (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [Function.uncurry, F]
    rw [norm_mul, norm_mul]
    have hnorm_exp : ‖Complex.exp (I * (p.1 : ℂ) * (tauEq28 c r1 r2 p.2 dt : ℂ))‖ = 1 := by
      have : I * (p.1 : ℂ) * (tauEq28 c r1 r2 p.2 dt : ℂ) =
          ((p.1 * tauEq28 c r1 r2 p.2 dt : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hnorm_ind : ‖I_band.indicator (fun _ => (1 : ℂ)) p.1‖ =
        I_band.indicator (fun _ => (1 : ℝ)) p.1 := by
      by_cases hp : p.1 ∈ I_band
      · simp [Set.indicator_of_mem hp]
      · simp [Set.indicator_of_notMem hp]
    rw [hnorm_ind, hnorm_exp, mul_one, Complex.norm_real]
  rw [integral_integral_swap hF_int]
  have hinner : ∀ r'' : V3,
      ∫ omega : ℝ, F omega r'' =
        (b : ℂ) * (((g r'' : ℝ) : ℂ) *
          Complex.exp (I * ((omega0 * tauEq28 c r1 r2 r'' dt : ℝ) : ℂ)) *
          ((Real.sinc (b / 2 * tauEq28 c r1 r2 r'' dt) : ℝ) : ℂ)) := by
    intro r''
    have hpull : (fun omega : ℝ => F omega r'') =
        fun omega : ℝ => ((g r'' : ℝ) : ℂ) *
          I_band.indicator (fun omega => Complex.exp (I * (omega : ℂ) * (tauEq28 c r1 r2 r'' dt : ℂ))) omega := by
      funext omega
      dsimp only [F]
      by_cases h : omega ∈ I_band
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
    rw [hpull, integral_const_mul, integral_indicator measurableSet_Icc]
    rw [integral_exp_I_band omega0 b (tauEq28 c r1 r2 r'' dt) hb]
    ring
  simp_rw [hinner]
  rw [integral_const_mul]
  rw [← mul_assoc, ← mul_assoc]
  congr 1
  push_cast
  ring
