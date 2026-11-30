-- Prove2me | solution 1 for RoughSurfaceScattering.small_circle_limit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T14:48:01.121461+00:00
-- url     : https://prove2.me/submissions/23e2eff7-3ba2-4037-897d-bb1161731405

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Filter Topology
open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering



noncomputable def Lam (w : R2) : ℝ := ‖w‖ ^ 2 * Real.log (‖w‖ ^ 2)

noncomputable def Lam' (w : R2) : R2 →L[ℝ] ℝ :=
  (Real.log (‖w‖ ^ 2) + 1) • (2 • innerSL ℝ w)

lemma Lam_eq (w : R2) : Lam w = ‖w‖ * (2 * (‖w‖ * Real.log ‖w‖)) := by
  rw [Lam, Real.log_pow]; push_cast; ring

lemma norm_Lam' (w : R2) : ‖Lam' w‖ = 2 * |2 * (‖w‖ * Real.log ‖w‖) + ‖w‖| := by
  rw [Lam', two_nsmul, ← two_smul ℝ, norm_smul, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_two, Real.log_pow]
  rw [show |(↑(2:ℕ) * Real.log ‖w‖ + 1)| * (2 * ‖w‖) = 2 * (|(↑(2:ℕ) * Real.log ‖w‖ + 1)| * ‖w‖)
    by ring, ← abs_of_nonneg (norm_nonneg w), ← abs_mul, abs_of_nonneg (norm_nonneg w)]
  push_cast; ring_nf

lemma tendsto_mul_log_norm :
    Tendsto (fun w : R2 => ‖w‖ * Real.log ‖w‖) (𝓝 0) (𝓝 0) := by
  have h := (Real.continuous_mul_log.comp continuous_norm).tendsto (0 : R2)
  simpa [Function.comp_def] using h

lemma Lam_hasFDerivAt (w : R2) : HasFDerivAt Lam (Lam' w) w := by
  by_cases hw : w = 0
  · subst hw
    have h0 : Lam' 0 = 0 := by simp [Lam']
    rw [h0, hasFDerivAt_iff_isLittleO_nhds_zero]
    simp only [zero_add, sub_zero]
    have hL0 : Lam 0 = 0 := by simp [Lam]
    rw [hL0]
    simp only [sub_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have := tendsto_mul_log_norm.eventually (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < c / 2))
    filter_upwards [this] with h hh
    rw [Real.dist_eq, sub_zero] at hh
    simp only [ContinuousLinearMap.zero_apply, sub_zero]
    rw [Lam_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg h), abs_mul, abs_two]
    nlinarith [norm_nonneg h]
  · have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
    have := (Real.hasDerivAt_mul_log hN).comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
    exact this

lemma Lam'_continuous : Continuous Lam' := by
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    have h0 : Lam' 0 = 0 := by simp [Lam']
    rw [ContinuousAt, h0]
    refine squeeze_zero_norm (fun w => (norm_Lam' w).le) ?_
    have : Tendsto (fun w : R2 => 2 * |2 * (‖w‖ * Real.log ‖w‖) + ‖w‖|) (𝓝 0) (𝓝 (2 * |2 * 0 + ‖(0:R2)‖|)) :=
      ((tendsto_mul_log_norm.const_mul 2).add (continuous_norm.tendsto 0)).abs.const_mul 2
    simpa using this
  · have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
    unfold Lam'
    refine ContinuousAt.smul (f := fun w : R2 => Real.log (‖w‖ ^ 2) + 1) ?_ ((innerSL ℝ (E := R2)).continuous.const_smul (2:ℕ)).continuousAt
    exact ((Real.continuousAt_log hN).comp (f := fun w : R2 => ‖w‖ ^ 2) (by fun_prop)).add continuousAt_const

lemma Lam_contDiff : ContDiff ℝ 1 Lam :=
  contDiff_one_iff_hasFDerivAt.mpr ⟨Lam', Lam'_continuous, Lam_hasFDerivAt⟩


lemma two_innerSL_norm (w : R2) : ‖2 • innerSL ℝ w‖ = 2 * ‖w‖ := by
  rw [two_nsmul, ← two_smul ℝ, norm_smul, Real.norm_two, innerSL_apply_norm]

lemma Lam'_hasFDerivAt (w : R2) (hw : w ≠ 0) :
    ∃ D : R2 →L[ℝ] R2 →L[ℝ] ℝ, HasFDerivAt Lam' D w ∧
      ‖D‖ ≤ 2 * |Real.log (‖w‖ ^ 2) + 1| + 4 := by
  have hN : ‖w‖ ^ 2 ≠ 0 := by positivity
  have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have h1 := (Real.hasDerivAt_log hN).comp_hasFDerivAt w (hasStrictFDerivAt_norm_sq w).hasFDerivAt
  have hc : HasFDerivAt (fun z : R2 => Real.log (‖z‖ ^ 2) + 1)
      ((‖w‖ ^ 2)⁻¹ • (2 • innerSL ℝ w)) w := h1.add_const 1
  have hT : HasFDerivAt (fun z : R2 => 2 • innerSL ℝ z) (2 • innerSL ℝ (E := R2)) w :=
    (innerSL ℝ (E := R2)).hasFDerivAt.const_smul 2
  have hD := hc.smul hT
  refine ⟨_, hD, ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, ContinuousLinearMap.coe_smul', Pi.smul_apply]
  have h1 := abs_real_inner_le_norm u v
  have h2 := abs_real_inner_le_norm w u
  have h3 := abs_real_inner_le_norm w v
  have hNpos : 0 < ‖w‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs]
  calc _ ≤ |Real.log (‖w‖ ^ 2) + 1| * (2 * |inner ℝ u v|) +
        (‖w‖ ^ 2)⁻¹ * (2 * |inner ℝ w u|) * (2 * |inner ℝ w v|) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hNpos), abs_two]
        have e : ((innerSL ℝ) u) v = inner ℝ u v := rfl
        rw [e, abs_mul (2:ℝ) (inner ℝ w v), abs_two]
    _ ≤ |Real.log (‖w‖ ^ 2) + 1| * (2 * (‖u‖ * ‖v‖)) +
        (‖w‖ ^ 2)⁻¹ * (2 * (‖w‖ * ‖u‖)) * (2 * (‖w‖ * ‖v‖)) := by gcongr
    _ = (2 * |Real.log (‖w‖ ^ 2) + 1| + 4) * ‖u‖ * ‖v‖ := by
        field_simp
        ring

/-- second derivative of `Q * Lam` away from the origin -/
lemma QLam_second (Q : R2 → ℝ) (hQ : ContDiff ℝ 2 Q) (w : R2) (hw : w ≠ 0) :
    ∃ D : R2 →L[ℝ] R2 →L[ℝ] ℝ, HasFDerivAt (fderiv ℝ (fun z => Q z * Lam z)) D w ∧
      ‖D‖ ≤ |Q w| * (2 * |Real.log (‖w‖ ^ 2) + 1| + 4) +
        2 * ‖fderiv ℝ Q w‖ * ‖Lam' w‖ + |Lam w| * ‖fderiv ℝ (fderiv ℝ Q) w‖ := by
  have hQd : Differentiable ℝ Q := hQ.differentiable (by norm_num)
  have hQ1 : ContDiff ℝ 1 (fderiv ℝ Q) := hQ.fderiv_right (by norm_num)
  have hQ1d : Differentiable ℝ (fderiv ℝ Q) := hQ1.differentiable (by norm_num)
  have hfd : fderiv ℝ (fun z => Q z * Lam z) = fun z => Q z • Lam' z + Lam z • fderiv ℝ Q z := by
    funext z
    exact ((hQd z).hasFDerivAt.mul (Lam_hasFDerivAt z)).fderiv
  obtain ⟨DL, hDL, hDLb⟩ := Lam'_hasFDerivAt w hw
  rw [hfd]
  have hD := ((hQd w).hasFDerivAt.smul hDL).add ((Lam_hasFDerivAt w).smul (hQ1d w).hasFDerivAt)
  refine ⟨_, hD, ?_⟩
  have hb := hDLb
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v => ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  have a1 := DL.le_opNorm₂ u v
  have a2 := (fderiv ℝ Q w).le_opNorm u
  have a3 := (Lam' w).le_opNorm v
  have a4 := (fderiv ℝ (fderiv ℝ Q) w).le_opNorm₂ u v
  have a5 := (Lam' w).le_opNorm u
  have a6 := (fderiv ℝ Q w).le_opNorm v
  rw [Real.norm_eq_abs] at *
  have hu := norm_nonneg u
  have hv := norm_nonneg v
  have hQ0 := abs_nonneg (Q w)
  have hL0 := abs_nonneg (Lam w)
  have hn1 := norm_nonneg (fderiv ℝ Q w)
  have hn2 := norm_nonneg (Lam' w)
  have hn3 := norm_nonneg (fderiv ℝ (fderiv ℝ Q) w)
  have hn4 := norm_nonneg DL
  calc _ ≤ |Q w| * |DL u v| + |fderiv ℝ Q w u| * |Lam' w v| +
        (|Lam w| * |fderiv ℝ (fderiv ℝ Q) w u v| + |Lam' w u| * |fderiv ℝ Q w v|) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_)
          ((abs_add_le _ _).trans ?_)) <;> rw [abs_mul, abs_mul]
    _ ≤ |Q w| * ((2 * |Real.log (‖w‖ ^ 2) + 1| + 4) * ‖u‖ * ‖v‖) +
        (‖fderiv ℝ Q w‖ * ‖u‖) * (‖Lam' w‖ * ‖v‖) +
        (|Lam w| * (‖fderiv ℝ (fderiv ℝ Q) w‖ * ‖u‖ * ‖v‖) +
          (‖Lam' w‖ * ‖u‖) * (‖fderiv ℝ Q w‖ * ‖v‖)) := by
        gcongr
        exact a1.trans (by gcongr)
    _ = _ := by ring


lemma integrableOn_norm_sub_inv (y : R2) :
    IntegrableOn (fun x : R2 => ‖x - y‖ ^ (-1 : ℝ)) (ball y 1) := by
  have hg : IntegrableOn (fun w : R2 => ‖w‖ ^ (-1 : ℝ)) (ball 0 1) := by
    refine integrableOn_ball_of_norm_le_rpow (μ := volume) (C := 1) (α := 1)
      (by simp [finrank_euclideanSpace]) (by simp [finrank_euclideanSpace])
      (Eventually.of_forall fun w => ?_) ?_
    · rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · exact (continuous_norm.measurable.pow_const _).aestronglyMeasurable
  have h1 := ((integrable_indicator_iff measurableSet_ball).mpr hg).comp_sub_right y
  rw [← integrable_indicator_iff measurableSet_ball]
  have e : (ball y 1).indicator (fun x : R2 => ‖x - y‖ ^ (-1 : ℝ)) =
      fun t => (ball 0 1).indicator (fun w : R2 => ‖w‖ ^ (-1 : ℝ)) (t - y) := by
    funext x
    simp only [Set.indicator, mem_ball, dist_eq_norm, sub_zero]
  rw [e]; exact h1

lemma memLp_log_bound (y : R2) (f : R2 → ℂ) (K : ℝ) (p : ENNReal) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    (hf : AEStronglyMeasurable f (volume.restrict (ball y 1)))
    (hb : ∀ x ∈ ball y 1, x ≠ y → ‖f x‖ ≤ K * (1 + |Real.log ‖x - y‖|)) :
    MemLp f p (volume.restrict (ball y 1)) := by
  set P := p.toReal with hPdef
  have hP : 1 ≤ P := by
    have := ENNReal.toReal_mono hp hp1
    simpa using this
  have hP0 : 0 < P := by linarith
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at hp1; simp at hp1
  rw [← integrable_norm_rpow_iff hf hp0 hp]
  set M := (|K| * (1 + P)) ^ P
  refine Integrable.mono' ((integrableOn_norm_sub_inv y).const_mul M)
    (hf.norm.aemeasurable.pow_const P).aestronglyMeasurable ?_
  have hne : ∀ᵐ x ∂(volume.restrict (ball y 1)), x ≠ y := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]; simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton y
  filter_upwards [hne, ae_restrict_mem measurableSet_ball] with x hxy hx
  set r := ‖x - y‖ with hr
  have hr0 : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hr1 : r < 1 := by rw [mem_ball, dist_eq_norm] at hx; exact hx
  have hl := Real.abs_log_mul_self_rpow_lt r (1 / P) hr0 hr1.le (by positivity)
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr0 _), one_div_one_div] at hl
  have hinv : r ^ (1 / P) * r ^ (-1 / P) = 1 := by
    rw [← Real.rpow_add hr0]; ring_nf; exact Real.rpow_zero r
  have hpos' : 0 < r ^ (-1 / P) := Real.rpow_pos_of_pos hr0 _
  have hlog : |Real.log r| ≤ P * r ^ (-1 / P) := by
    have := mul_lt_mul_of_pos_right hl hpos'
    rw [mul_assoc, hinv, mul_one] at this
    exact this.le
  have hone : 1 ≤ r ^ (-1 / P) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1.le (by
      rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hfx : ‖f x‖ ≤ |K| * (1 + P) * r ^ (-1 / P) := by
    calc ‖f x‖ ≤ K * (1 + |Real.log r|) := hb x hx hxy
      _ ≤ |K| * (1 + |Real.log r|) := by
          gcongr
          exact le_abs_self K
      _ ≤ |K| * (r ^ (-1 / P) + P * r ^ (-1 / P)) := by gcongr
      _ = _ := by ring
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc ‖f x‖ ^ P ≤ (|K| * (1 + P) * r ^ (-1 / P)) ^ P :=
        Real.rpow_le_rpow (norm_nonneg _) hfx hP0.le
    _ = M * r ^ (-1 : ℝ) := by
        rw [Real.mul_rpow (by positivity) hpos'.le, ← Real.rpow_mul hr0.le]
        congr 2
        field_simp


lemma contDiff_powerSeries (c : ℕ → ℝ)
    (hc : ∀ r : ℝ, 0 ≤ r → Summable fun n => |c n| * r ^ n) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t : ℝ => ∑' n, c n * t ^ n) := by
  set p := FormalMultilinearSeries.ofScalars ℝ c
  have hrad : p.radius = ⊤ := by
    refine p.radius_eq_top_of_summable_norm fun r => ?_
    refine ((hc r r.2)).congr fun n => ?_
    rw [FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs]
  have hps := p.hasFPowerSeriesOnBall (by rw [hrad]; exact ENNReal.zero_lt_top)
  have han : AnalyticOnNhd ℝ p.sum Set.univ := by
    intro y _
    exact hps.analyticAt_of_mem (by rw [hrad]; simp)
  have hsum : p.sum = fun t : ℝ => ∑' n, c n * t ^ n := by
    funext t
    simp only [FormalMultilinearSeries.sum, p, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul]
  rw [← hsum]
  exact han.contDiff
lemma harmonic_le_self (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]
    push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
    linarith

lemma harmonic_nonneg' (n : ℕ) : (0 : ℝ) ≤ harmonic n := by
  unfold harmonic
  push_cast
  exact Finset.sum_nonneg fun i _ => by positivity

/-- Coefficients of `J₀(x) = P_J((x/2)²)`. -/
noncomputable def cJ (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((m.factorial : ℝ) ^ 2)

/-- Coefficients of the series part of `Y₀`: `∑ (-1)^m H_{m+1} (x/2)^{2(m+1)}/((m+1)!)² =
t · P_S(t)` with `t = (x/2)²`. -/
noncomputable def cS (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (harmonic (m + 1) : ℝ) / (((m + 1).factorial : ℝ) ^ 2)

noncomputable def PJ (t : ℝ) : ℝ := ∑' m, cJ m * t ^ m
noncomputable def PS (t : ℝ) : ℝ := ∑' m, cS m * t ^ m

lemma fact_sq_ge (m : ℕ) : (m.factorial : ℝ) ≤ (m.factorial : ℝ) ^ 2 := by
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  nlinarith

lemma contDiff_PJ {n : WithTop ℕ∞} : ContDiff ℝ n PJ := by
  refine contDiff_powerSeries cJ (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity),
    div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge n)

lemma contDiff_PS {n : WithTop ℕ∞} : ContDiff ℝ n PS := by
  refine contDiff_powerSeries cS (fun r hr => ?_)
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hH := harmonic_le_self (n + 1)
  have hH0 := harmonic_nonneg' (n + 1)
  have hfs : ((n + 1).factorial : ℝ) = (n + 1) * n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
  push_cast at hH hn1 ⊢
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hf]
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr n.factorial_ne_zero
  have hr0 : 0 ≤ r ^ n := by positivity
  have ha : (harmonic (n + 1) : ℝ) * n.factorial ≤ (n + 1) * n.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hx1 : (1 : ℝ) ≤ (n + 1) * n.factorial := by nlinarith
  have hb : ((n : ℝ) + 1) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := by nlinarith
  have : (harmonic (n + 1) : ℝ) * n.factorial ≤ ((n + 1) * n.factorial) ^ 2 := ha.trans hb
  nlinarith

lemma besselJ0_eq (x : ℝ) : besselJ0 x = PJ ((x / 2) ^ 2) := by
  unfold besselJ0 PJ cJ
  congr 1; funext m
  rw [← pow_mul]; ring

lemma besselY0_eq (x : ℝ) :
    besselY0 x = 2 / Real.pi * (Real.log (x / 2) + Real.eulerMascheroniConstant) *
      PJ ((x / 2) ^ 2) + 2 / Real.pi * ((x / 2) ^ 2 * PS ((x / 2) ^ 2)) := by
  unfold besselY0
  rw [besselJ0_eq]
  congr 2
  unfold PS cS
  rw [← tsum_mul_left]
  congr 1; funext m
  rw [← pow_mul, pow_succ]; ring

/-- `t = (k|y|/2)²`. -/
noncomputable def tq (k : ℝ) (y : R2) : ℝ := (k * ‖y‖ / 2) ^ 2

/-- Smooth factor in front of the logarithmic singularity: `a(y) = J₀(k|y|)`. -/
noncomputable def aF (k : ℝ) (y : R2) : ℂ := (PJ (tq k y) : ℂ)

/-- Smooth remainder `b(y)` of `Φ_k`. -/
noncomputable def bF (k : ℝ) (y : R2) : ℂ :=
  (Complex.I / 4 - (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (PJ (tq k y) : ℂ) - (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)

lemma contDiff_tq (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (tq k) := by
  have : tq k = fun y : R2 => (k ^ 2 / 4) * ‖y‖ ^ 2 := by
    funext y; unfold tq; ring
  rw [this]
  exact contDiff_const.mul (contDiff_norm_sq ℝ)

lemma contDiff_bF (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bF k) := by
  have h1 : ContDiff ℝ n (fun y : R2 => (PJ (tq k y) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h2 : ContDiff ℝ n (fun y : R2 =>
      (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_tq k).mul (contDiff_PS.comp (contDiff_tq k))))
  exact (contDiff_const.mul h1).sub h2

lemma aF_zero (k : ℝ) : aF k 0 = 1 := by
  simp only [aF, tq, norm_zero, mul_zero, zero_div]
  norm_num [PJ, cJ]
  rw [tsum_eq_single 0]
  · simp
  · intro m hm; simp [zero_pow hm]

/-- `Φ_k(x,z) = a(x-z) Φ₀(x,z) + b(x-z)` away from the source point. -/
lemma phi_decomp (k : ℝ) (hk : 0 < k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bF k (x - z) := by
  have hr : 0 < ‖x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hlog : Real.log (k * ‖x - z‖ / 2) = Real.log ‖x - z‖ + Real.log (k / 2) := by
    rw [show k * ‖x - z‖ / 2 = ‖x - z‖ * (k / 2) by ring,
      Real.log_mul hr.ne' (by positivity)]
  have hlog2 : Real.log (1 / ‖x - z‖) = -Real.log ‖x - z‖ := by rw [one_div, Real.log_inv]
  simp only [Phi, hk.ne', if_false, if_true, hankel01, aF, bF, tq]
  rw [besselJ0_eq, besselY0_eq, hlog, hlog2]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring


lemma abs_cJ_le (m : ℕ) : |cJ m| ≤ 1 / (m.factorial : ℝ) := by
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  rw [cJ, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) hf (fact_sq_ge m)

lemma summable_cJ (x : ℝ) : Summable fun m => cJ m * x ^ m := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, div_eq_mul_one_div, mul_comm (|x| ^ m)]
  exact mul_le_mul_of_nonneg_right (abs_cJ_le m) (by positivity)

noncomputable def dJ (A B : ℝ) (m : ℕ) : ℝ := cJ (m + 1) * (A ^ (m + 1) - B ^ (m + 1))

noncomputable def qJ (A B : ℝ) (t : ℝ) : ℝ := ∑' m, dJ A B m * t ^ m

lemma contDiff_qJ (A B : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (qJ A B) := by
  refine contDiff_powerSeries (dJ A B) (fun r hr => ?_)
  have hs := ((Real.summable_pow_div_factorial (|A| * r)).mul_left |A|).add
    ((Real.summable_pow_div_factorial (|B| * r)).mul_left |B|)
  refine hs.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have h1 : |cJ (m + 1)| ≤ 1 / (m.factorial : ℝ) := by
    refine (abs_cJ_le (m + 1)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) hf (by exact_mod_cast Nat.factorial_le (by omega))
  have h2 : |A ^ (m + 1) - B ^ (m + 1)| ≤ |A| * |A| ^ m + |B| * |B| ^ m := by
    refine (abs_sub _ _).trans ?_
    rw [abs_pow, abs_pow, pow_succ', pow_succ']
  calc |dJ A B m| * r ^ m ≤ (1 / (m.factorial : ℝ)) * (|A| * |A| ^ m + |B| * |B| ^ m) * r ^ m := by
        rw [dJ, abs_mul]; gcongr
    _ = _ := by rw [mul_pow, mul_pow]; field_simp

lemma PJ_sub (A B t : ℝ) : PJ (A * t) - PJ (B * t) = t * qJ A B t := by
  unfold PJ qJ
  rw [← (summable_cJ (A * t)).tsum_sub (summable_cJ (B * t))]
  have hs : Summable fun m => cJ m * (A * t) ^ m - cJ m * (B * t) ^ m :=
    (summable_cJ (A * t)).sub (summable_cJ (B * t))
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  simp only [pow_zero, sub_self, zero_add]
  congr 1; funext m
  rw [dJ]; ring

noncomputable def bG (k : ℝ) (w : R2) : ℂ := if k = 0 then 0 else bF k w

lemma contDiff_bG (k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (bG k) := by
  unfold bG
  by_cases hk : k = 0
  · simp only [hk, if_true]; exact contDiff_const
  · simp only [hk, if_false]; exact contDiff_bF k

lemma aF_eq (k : ℝ) (w : R2) : aF k w = (PJ (k ^ 2 / 4 * ‖w‖ ^ 2) : ℂ) := by
  unfold aF tq; congr 2; ring

lemma phi0_eq (x z : R2) :
    Phi 0 x z = ((-(1 / (4 * Real.pi)) * Real.log (‖x - z‖ ^ 2) : ℝ) : ℂ) := by
  simp only [Phi, if_true]
  congr 1
  rw [Real.log_pow, one_div, one_div, Real.log_inv]; push_cast; field_simp; ring

lemma phi_decomp' (k : ℝ) (hk : 0 ≤ k) (x z : R2) (hx : x ≠ z) :
    Phi k x z = aF k (x - z) * Phi 0 x z + bG k (x - z) := by
  rcases hk.lt_or_eq with hk | hk
  · rw [phi_decomp k hk x z hx]; simp [bG, hk.ne']
  · subst hk
    have : aF 0 (x - z) = 1 := by
      rw [aF_eq, ← aF_zero 0, aF_eq]; simp
    simp [this, bG]

lemma phi_diff_eq (k k1 : ℝ) (hk : 0 ≤ k) (hk1 : 0 ≤ k1) (x y : R2) (hx : x ≠ y) :
    Phi k1 x y - Phi k x y =
      ((-(1 / (4 * Real.pi)) * (qJ (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2) * Lam (x - y)) : ℝ) : ℂ) +
        (bG k1 (x - y) - bG k (x - y)) := by
  rw [phi_decomp' k1 hk1 x y hx, phi_decomp' k hk x y hx, aF_eq, aF_eq, phi0_eq]
  have key := PJ_sub (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2)
  have keyC : (PJ (k1 ^ 2 / 4 * ‖x - y‖ ^ 2) : ℂ) - (PJ (k ^ 2 / 4 * ‖x - y‖ ^ 2) : ℂ) =
      ((‖x - y‖ ^ 2 * qJ (k1 ^ 2 / 4) (k ^ 2 / 4) (‖x - y‖ ^ 2) : ℝ) : ℂ) := by
    rw [← key]; push_cast; ring
  unfold Lam
  push_cast
  push_cast at keyC
  linear_combination (-(1 / (4 * (Real.pi : ℂ))) * (Real.log (‖x - y‖ ^ 2) : ℂ)) * keyC


lemma phi0_contDiffOn2 (z : R2) :
    ContDiffOn ℝ 2 (fun x' : R2 => Phi 0 x' z) {x | x ≠ z} := by
  intro x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  have hn : ContDiffAt ℝ 2 (fun x' : R2 => ‖x' - z‖) x :=
    (contDiffAt_norm ℝ hx').comp x ((contDiffAt_id).sub contDiffAt_const)
  have hpos : 0 < ‖x - z‖ := norm_pos_iff.mpr hx'
  have hinv : ContDiffAt ℝ 2 (fun x' : R2 => 1 / ‖x' - z‖) x := by
    have := (contDiffAt_inv ℝ hpos.ne').comp x hn
    simpa [one_div, Function.comp_def] using this
  have hlog : ContDiffAt ℝ 2 (fun x' : R2 => Real.log (1 / ‖x' - z‖)) x :=
    (Real.contDiffAt_log.mpr (by positivity)).comp x hinv
  have hreal : ContDiffAt ℝ 2
      (fun x' : R2 => 1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖)) x :=
    contDiffAt_const.mul hlog
  have hc : ContDiffAt ℝ 2
      (fun x' : R2 => ((1 / (2 * Real.pi) * Real.log (1 / ‖x' - z‖) : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hreal
  simpa [Phi] using hc.contDiffWithinAt

lemma phi_contDiffOn2 (k : ℝ) (hk : 0 ≤ k) (z : R2) :
    ContDiffOn ℝ 2 (fun x => Phi k x z) {x | x ≠ z} := by
  have hs : ContDiff ℝ 2 (fun x : R2 => x - z) := contDiff_id.sub contDiff_const
  have haF : ContDiff ℝ 2 (aF k) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_PJ.comp (contDiff_tq k))
  have h1 : ContDiffOn ℝ 2 (fun x => aF k (x - z) * Phi 0 x z + bG k (x - z)) {x | x ≠ z} :=
    ((haF.comp hs).contDiffOn.mul (phi0_contDiffOn2 z)).add ((contDiff_bG k).comp hs).contDiffOn
  exact h1.congr fun x hx => phi_decomp' k hk x z hx

theorem dcd (k : ℝ) (hk : 0 ≤ k) (z ν : R2) :
    ContDiffOn ℝ 1 (dipoleSource k z ν) {x | x ≠ z} := by
  have hU : IsOpen {x : R2 | x ≠ z} := isOpen_ne
  have h := (phi_contDiffOn2 k hk z).fderiv_of_isOpen hU (m := 1) (by norm_num)
  exact h.clm_apply contDiffOn_const


lemma pt_smul' (ε a b : ℝ) : pt (ε * a) (ε * b) = ε • pt a b := by
  ext i; fin_cases i <;> simp [pt]

lemma norm_pt_cs (ψ : ℝ) : ‖pt (Real.cos ψ) (Real.sin ψ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [pt, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma abs_coord_le (y : R2) (i : Fin 2) : |y i| ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_two]
  fin_cases i <;> simp [Real.norm_eq_abs, sq_abs] <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

lemma Phir_eq (k h : ℝ) (x : R2) :
    (fun y => Phi k x (refl h y)) = fun y => Phi k y (refl h x) := by
  funext y
  have : ‖x - refl h y‖ = ‖y - refl h x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_two, RoughSurfaceScattering.refl, RoughSurfaceScattering.pt,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    simp
    ring
  unfold Phi; rw [this]

lemma PJ_zero : PJ 0 = 1 := by
  have := aF_zero 1
  rw [aF_eq] at this
  simpa using this

/-- value of Φ along a ray from the pole -/
lemma phi_ray (k : ℝ) (hk : 0 < k) (x e : R2) (he : ‖e‖ = 1) (s : ℝ) (hs : s ≠ 0) :
    Phi k x (x + s • e) =
      ((PJ (k ^ 2 / 4 * s ^ 2) * (-(1 / (4 * Real.pi)) * Real.log (s ^ 2)) : ℝ) : ℂ) +
        bG k (-(s • e)) := by
  have hne : x ≠ x + s • e := by
    intro h0
    have : s • e = 0 := by
      have := congrArg (fun y => y - x) h0; simpa using this.symm
    rcases smul_eq_zero.mp this with h1 | h1
    · exact hs h1
    · rw [h1, norm_zero] at he; exact zero_ne_one he
  rw [phi_decomp' k hk.le x _ hne, aF_eq, phi0_eq]
  have e1 : x - (x + s • e) = -(s • e) := by abel
  have e2 : ‖x - (x + s • e)‖ ^ 2 = s ^ 2 := by
    rw [e1, norm_neg, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
  rw [e2, e1]
  push_cast; ring

noncomputable def aR (k s : ℝ) : ℝ := PJ (k ^ 2 / 4 * s ^ 2)
noncomputable def aR' (k s : ℝ) : ℝ := deriv PJ (k ^ 2 / 4 * s ^ 2) * (k ^ 2 / 4 * (2 * s))
noncomputable def lR (s : ℝ) : ℝ := -(1 / (4 * Real.pi)) * Real.log (s ^ 2)
noncomputable def lR' (s : ℝ) : ℝ := -(1 / (4 * Real.pi)) * ((2 * s) / s ^ 2)

lemma hasDerivAt_ray (k : ℝ) (e : R2) (s : ℝ) (hs : s ≠ 0) :
    HasDerivAt (fun s : ℝ => ((aR k s * lR s : ℝ) : ℂ) + bG k (-(s • e)))
      (((aR' k s * lR s + aR k s * lR' s : ℝ) : ℂ) + fderiv ℝ (bG k) (-(s • e)) (-e)) s := by
  have hin : HasDerivAt (fun s : ℝ => k ^ 2 / 4 * s ^ 2) (k ^ 2 / 4 * (2 * s)) s := by
    have := (hasDerivAt_pow 2 s).const_mul (k ^ 2 / 4)
    exact this.congr_deriv (by norm_num)
  have ha : HasDerivAt (aR k) (aR' k s) s := by
    have hP : HasDerivAt PJ (deriv PJ (k ^ 2 / 4 * s ^ 2)) (k ^ 2 / 4 * s ^ 2) :=
      ((contDiff_PJ (n := 1)).differentiable one_ne_zero _).hasDerivAt
    exact hP.comp s hin
  have hl : HasDerivAt lR (lR' s) s := by
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * s) s := by
      exact (hasDerivAt_pow 2 s).congr_deriv (by norm_num)
    exact (h2.log (pow_ne_zero 2 hs)).const_mul _
  have hb : HasDerivAt (fun s : ℝ => bG k (-(s • e))) (fderiv ℝ (bG k) (-(s • e)) (-e)) s := by
    have hL : HasDerivAt (fun s : ℝ => -(s • e)) (-e) s := by
      have := ((hasDerivAt_id s).smul_const e).neg
      simp only [id, one_smul] at this
      exact this
    have hB : HasFDerivAt (bG k) (fderiv ℝ (bG k) (-(s • e))) (-(s • e)) :=
      ((contDiff_bG k (n := 1)).differentiable one_ne_zero _).hasFDerivAt
    exact hB.comp_hasDerivAt s hL
  exact ((ha.mul hl).ofReal_comp).add hb

lemma fderiv_ray (k : ℝ) (hk : 0 < k) (x e : R2) (he : ‖e‖ = 1) (s : ℝ) (hs : s ≠ 0) :
    fderiv ℝ (fun y => Phi k x y) (x + s • e) e =
      ((aR' k s * lR s + aR k s * lR' s : ℝ) : ℂ) + fderiv ℝ (bG k) (-(s • e)) (-e) := by
  have hne : x + s • e ≠ x := by
    intro h0
    have : s • e = 0 := by
      have := congrArg (fun y => y - x) h0; simpa using this
    rcases smul_eq_zero.mp this with h1 | h1
    · exact hs h1
    · rw [h1, norm_zero] at he; exact zero_ne_one he
  have hD : DifferentiableAt ℝ (fun y' => Phi k x y') (x + s • e) := by
    have e1 : (fun y' => Phi k x y') = fun y' => Phi k y' x := by
      funext y'; unfold Phi; rw [norm_sub_rev]
    rw [e1]
    exact ((phi_contDiffOn2 k hk.le x).differentiableOn (by norm_num) _ hne).differentiableAt
      (isOpen_ne.mem_nhds hne)
  have hL : HasDerivAt (fun s : ℝ => x + s • e) e s := by
    have := ((hasDerivAt_id s).smul_const e).const_add x
    simpa using this
  have h1 := hD.hasFDerivAt.comp_hasDerivAt s hL
  have h2 := hasDerivAt_ray k e s hs
  have hev : (fun s : ℝ => ((aR k s * lR s : ℝ) : ℂ) + bG k (-(s • e))) =ᶠ[𝓝 s]
      ((fun y => Phi k x y) ∘ fun s : ℝ => x + s • e) := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    simp only [Function.comp_apply]
    rw [phi_ray k hk x e he t ht]; rfl
  exact (h2.congr_of_eventuallyEq hev.symm).unique h1 |>.symm

lemma bound_aux (a b c d f g p w : ℂ) (ε : ℝ) (hε : 0 ≤ ε) :
    ‖a * (b + (ε : ℂ) * c - (ε : ℂ) * d) - (f + (ε : ℂ) * g - (ε : ℂ) * p) * w‖ ≤
      ‖a‖ * (‖b‖ + ε * ‖c‖ + ε * ‖d‖) + (‖f‖ + ε * ‖g‖ + ε * ‖p‖) * ‖w‖ := by
  have hn : ‖(ε : ℂ)‖ = ε := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hε]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  gcongr
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hn]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hn]
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hn]
    gcongr
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hn]

lemma eps_lR_tendsto : Tendsto (fun ε : ℝ => ε * lR ε) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun ε : ℝ => -(1 / (4 * Real.pi)) * (2 * (ε * Real.log ε))) (𝓝 0)
      (𝓝 (-(1 / (4 * Real.pi)) * (2 * (0 * Real.log 0)))) :=
    (continuous_const.mul (continuous_const.mul Real.continuous_mul_log)).tendsto 0
  rw [show (-(1 / (4 * Real.pi)) * (2 * (0 * Real.log 0)) : ℝ) = 0 by simp] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards with ε
  simp only [lR, Real.log_pow]; push_cast; ring

lemma eps_lR'_eq (ε : ℝ) (hε : ε ≠ 0) : ε * lR' ε = -(1 / (2 * Real.pi)) := by
  simp only [lR']
  field_simp
  ring

lemma aR_tendsto (k : ℝ) : Tendsto (aR k) (𝓝[>] 0) (𝓝 1) := by
  have hc : Continuous (aR k) :=
    (contDiff_PJ (n := 0)).continuous.comp (continuous_const.mul (continuous_pow 2))
  have := hc.tendsto 0
  simp only [aR, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, PJ_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma aR'_tendsto (k : ℝ) : Tendsto (aR' k) (𝓝[>] 0) (𝓝 (aR' k 0)) := by
  have hc : Continuous (aR' k) :=
    ((contDiff_PJ (n := 1)).continuous_deriv le_rfl).comp
      (continuous_const.mul (continuous_pow 2)) |>.mul
      (continuous_const.mul (continuous_const.mul continuous_id))
  exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds

lemma R_tendsto (k : ℝ) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * ((aR' k ε * lR ε + aR k ε * lR' ε : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 ((-(1 / (2 * Real.pi)) : ℝ) : ℂ)) := by
  have h : Tendsto (fun ε : ℝ => aR' k ε * (ε * lR ε) + aR k ε * (-(1 / (2 * Real.pi))))
      (𝓝[>] 0) (𝓝 (aR' k 0 * 0 + 1 * (-(1 / (2 * Real.pi))))) :=
    ((aR'_tendsto k).mul eps_lR_tendsto).add ((aR_tendsto k).mul tendsto_const_nhds)
  rw [show aR' k 0 * 0 + 1 * (-(1 / (2 * Real.pi))) = -(1 / (2 * Real.pi)) by ring] at h
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : ε ≠ 0 := ne_of_gt hε
  simp only [Function.comp_apply]
  rw [← eps_lR'_eq ε hε']
  push_cast; ring

lemma A_tendsto (k : ℝ) :
    Tendsto (fun ε : ℝ => (ε : ℂ) * ((aR k ε * lR ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => aR k ε * (ε * lR ε)) (𝓝[>] 0) (𝓝 (1 * 0)) :=
    (aR_tendsto k).mul eps_lR_tendsto
  rw [mul_zero] at h
  have := Complex.continuous_ofReal.continuousAt.tendsto.comp h
  rw [Complex.ofReal_zero] at this
  refine this.congr' ?_
  filter_upwards with ε
  simp only [Function.comp_apply]; push_cast; ring

noncomputable def eψ (ψ : ℝ) : R2 := pt (Real.cos ψ) (Real.sin ψ)

lemma continuous_eψ : Continuous eψ := by
  have : eψ = fun ψ => (EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos ψ, Real.sin ψ] := by
    funext ψ; rfl
  rw [this]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using Real.continuous_cos
  · simpa using Real.continuous_sin

lemma norm_eψ (ψ : ℝ) : ‖eψ ψ‖ = 1 := norm_pt_cs ψ

noncomputable def Fn (k h : ℝ) (v : R2 → ℂ) (x : R2) (ε ψ : ℝ) : ℂ :=
  v (x + ε • eψ ψ) *
      ((ε : ℂ) * ((aR' k ε * lR ε + aR k ε * lR' ε : ℝ) : ℂ) +
        (ε : ℂ) * fderiv ℝ (bG k) (-(ε • eψ ψ)) (-eψ ψ) -
        (ε : ℂ) * fderiv ℝ (fun y => Phi k x (refl h y)) (x + ε • eψ ψ) (eψ ψ)) -
    ((ε : ℂ) * ((aR k ε * lR ε : ℝ) : ℂ) + (ε : ℂ) * bG k (-(ε • eψ ψ)) -
        (ε : ℂ) * Phi k x (refl h (x + ε • eψ ψ))) *
      fderiv ℝ v (x + ε • eψ ψ) (eψ ψ)

lemma integrand_eq (k : ℝ) (hk : 0 < k) (h : ℝ) (v : R2 → ℂ) (x : R2) (ε ψ : ℝ) (hε : ε ≠ 0)
    (hq : x + ε • eψ ψ ≠ refl h x) :
    (v (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) *
            fderiv ℝ (fun y => Phi k x y - Phi k x (refl h y)) (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ))
              (pt (Real.cos ψ) (Real.sin ψ)) -
          (Phi k x (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) -
              Phi k x (refl h (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)))) *
            fderiv ℝ v (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) (pt (Real.cos ψ) (Real.sin ψ))) * ε
      = Fn k h v x ε ψ := by
  have he : ‖eψ ψ‖ = 1 := norm_pt_cs ψ
  rw [pt_smul']
  change (v (x + ε • eψ ψ) *
            fderiv ℝ (fun y => Phi k x y - Phi k x (refl h y)) (x + ε • eψ ψ) (eψ ψ) -
          (Phi k x (x + ε • eψ ψ) - Phi k x (refl h (x + ε • eψ ψ))) *
            fderiv ℝ v (x + ε • eψ ψ) (eψ ψ)) * ε = _
  have hne : x + ε • eψ ψ ≠ x := by
    intro h0
    have : ε • eψ ψ = 0 := by
      have := congrArg (fun y => y - x) h0; simpa using this
    rcases smul_eq_zero.mp this with h1 | h1
    · exact hε h1
    · rw [h1, norm_zero] at he; exact zero_ne_one he
  have hD1 : DifferentiableAt ℝ (fun y' => Phi k x y') (x + ε • eψ ψ) := by
    have e1 : (fun y' => Phi k x y') = fun y' => Phi k y' x := by
      funext y'; unfold Phi; rw [norm_sub_rev]
    rw [e1]
    exact ((phi_contDiffOn2 k hk.le x).differentiableOn (by norm_num) _ hne).differentiableAt
      (isOpen_ne.mem_nhds hne)
  have hD2 : DifferentiableAt ℝ (fun y' => Phi k x (refl h y')) (x + ε • eψ ψ) := by
    rw [Phir_eq]
    exact ((phi_contDiffOn2 k hk.le _).differentiableOn (by norm_num) _ hq).differentiableAt
      (isOpen_ne.mem_nhds hq)
  rw [fderiv_fun_sub hD1 hD2, ContinuousLinearMap.sub_apply, fderiv_ray k hk x _ he ε hε,
    phi_ray k hk x _ he ε hε]
  unfold Fn
  simp only [aR, lR]
  ring

theorem solution (k : ℝ) (hk : 0 < k) (h : ℝ) (O : Set R2) (hO : IsOpen O)
    (v : R2 → ℂ) (hv : ContDiffOn ℝ 2 v O) (x : R2) (hxO : x ∈ O) (hx : x 1 < h) :
    Filter.Tendsto (fun ε : ℝ => ∫ ψ in (0 : ℝ)..(2 * Real.pi),
        (v (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) *
            fderiv ℝ (fun y => Phi k x y - Phi k x (refl h y)) (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ))
              (pt (Real.cos ψ) (Real.sin ψ)) -
          (Phi k x (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) -
              Phi k x (refl h (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)))) *
            fderiv ℝ v (x + pt (ε * Real.cos ψ) (ε * Real.sin ψ)) (pt (Real.cos ψ) (Real.sin ψ))) * ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-v x)) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hO x hxO
  set r0 := min (r / 2) (min (h - x 1) 1) with hr0def
  have hr0 : 0 < r0 := lt_min (by linarith) (lt_min (by linarith) one_pos)
  have hr0r : r0 < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hr0h : r0 ≤ h - x 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hr01 : r0 ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  set K := Metric.closedBall x r0 with hK
  have hKO : K ⊆ O := fun q hq => hball (lt_of_le_of_lt (Metric.mem_closedBall.mp hq) hr0r)
  have hKx' : ∀ q ∈ K, q ≠ refl h x := by
    intro q hq heq
    have h1 := abs_coord_le (q - x) 1
    have h2 : ‖q - x‖ ≤ r0 := by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hq
    have h3 : (q - x) 1 = 2 * (h - x 1) := by
      rw [heq]; simp [RoughSurfaceScattering.refl, RoughSurfaceScattering.pt]; ring
    rw [h3, abs_of_pos (by linarith)] at h1
    linarith
  set U' : Set R2 := {y | y ≠ refl h x}
  have hU' : IsOpen U' := isOpen_ne
  have hΦr : ContDiffOn ℝ 2 (fun y => Phi k x (refl h y)) U' := by
    rw [Phir_eq]; exact phi_contDiffOn2 k hk.le _
  have hvc := hv.continuousOn
  have hdv := hv.continuousOn_fderiv_of_isOpen hO (by norm_num)
  have hdr := hΦr.continuousOn_fderiv_of_isOpen hU' (by norm_num)
  have hrc := hΦr.continuousOn
  have hbc : Continuous (bG k) := (contDiff_bG k (n := 0)).continuous
  have hdb : Continuous (fderiv ℝ (bG k)) := (contDiff_bG k (n := 1)).continuous_fderiv one_ne_zero
  -- uniform bound on the compact ball
  set m : R2 → ℝ := fun q => ‖v q‖ + ‖fderiv ℝ v q‖ +
    ‖fderiv ℝ (fun y => Phi k x (refl h y)) q‖ + ‖Phi k x (refl h q)‖ +
    ‖fderiv ℝ (bG k) (x - q)‖ + ‖bG k (x - q)‖ with hmdef
  have hmc : ContinuousOn m K := by
    have hs : Continuous (fun q : R2 => x - q) := continuous_const.sub continuous_id
    have hKU : K ⊆ U' := fun q hq => hKx' q hq
    exact ((((((hvc.mono hKO).norm).add ((hdv.mono hKO).norm)).add ((hdr.mono hKU).norm)).add
      ((hrc.mono hKU).norm)).add ((hdb.comp hs).continuousOn.norm)).add
      ((hbc.comp hs).continuousOn.norm)
  obtain ⟨M, hM⟩ := (isCompact_closedBall x r0).exists_bound_of_continuousOn hmc
  have hM0 : ∀ q ∈ K, ‖v q‖ ≤ M ∧ ‖fderiv ℝ v q‖ ≤ M ∧
      ‖fderiv ℝ (fun y => Phi k x (refl h y)) q‖ ≤ M ∧ ‖Phi k x (refl h q)‖ ≤ M ∧
      ‖fderiv ℝ (bG k) (x - q)‖ ≤ M ∧ ‖bG k (x - q)‖ ≤ M := by
    intro q hq
    have := hM q hq
    rw [Real.norm_eq_abs, hmdef] at this
    have h6 := le_abs_self (m q)
    simp only [hmdef] at h6
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      nlinarith [norm_nonneg (v q), norm_nonneg (fderiv ℝ v q),
        norm_nonneg (fderiv ℝ (fun y => Phi k x (refl h y)) q), norm_nonneg (Phi k x (refl h q)),
        norm_nonneg (fderiv ℝ (bG k) (x - q)), norm_nonneg (bG k (x - q))]
  have hqK : ∀ ε ψ, 0 ≤ ε → ε ≤ r0 → x + ε • eψ ψ ∈ K := by
    intro ε ψ h0 h1
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eψ ψ,
      mul_one, Real.norm_eq_abs, abs_of_nonneg h0]
    exact h1
  have hxq : ∀ (ε ψ : ℝ), x - (x + ε • eψ ψ) = -(ε • eψ ψ) := fun ε ψ => by rw [sub_add_cancel_left]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ r0 := by
    filter_upwards [Ioo_mem_nhdsGT hr0] with ε hε using ⟨hε.1, hε.2.le⟩
  -- bounds for R and A
  obtain hRb := (R_tendsto k).norm.eventually (gt_mem_nhds (lt_add_one ‖(((-(1 / (2 * Real.pi))) : ℝ) : ℂ)‖))
  obtain hAb := (A_tendsto k).norm.eventually (gt_mem_nhds (lt_add_one ‖(0 : ℂ)‖))
  set BR := ‖(((-(1 / (2 * Real.pi))) : ℝ) : ℂ)‖ + 1
  set BA := ‖(0 : ℂ)‖ + 1
  set c : ℂ := v x * (((-(1 / (2 * Real.pi))) : ℝ) : ℂ) with hcdef
  have hmain : Tendsto (fun ε : ℝ => ∫ ψ in (0 : ℝ)..(2 * Real.pi), Fn k h v x ε ψ) (𝓝[>] 0)
      (𝓝 (∫ ψ in (0 : ℝ)..(2 * Real.pi), c)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => M * (BR + M + M) + (BA + M + M) * M) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hev] with ε hε
      refine Continuous.aestronglyMeasurable ?_
      have hq : Continuous (fun ψ => x + ε • eψ ψ) :=
        continuous_const.add (continuous_eψ.const_smul ε)
      have hO' : ∀ ψ, x + ε • eψ ψ ∈ O := fun ψ => hKO (hqK ε ψ hε.1.le hε.2)
      have hU'' : ∀ ψ, x + ε • eψ ψ ∈ U' := fun ψ => hKx' _ (hqK ε ψ hε.1.le hε.2)
      have hs : Continuous (fun ψ => -(ε • eψ ψ)) := (continuous_eψ.const_smul ε).neg
      have c1 := hvc.comp_continuous hq hO'
      have c2 := (hdv.comp_continuous hq hO').clm_apply continuous_eψ
      have c3 := (hdr.comp_continuous hq hU'').clm_apply continuous_eψ
      have c4 := hrc.comp_continuous hq hU''
      have c5 := (hdb.comp hs).clm_apply continuous_eψ.neg
      have c6 := hbc.comp hs
      unfold Fn
      exact (c1.mul ((continuous_const.add (continuous_const.mul c5)).sub
        (continuous_const.mul c3))).sub
        (((continuous_const.add (continuous_const.mul c6)).sub (continuous_const.mul c4)).mul c2)
    · filter_upwards [hev, hRb, hAb] with ε hε hR hA
      refine Filter.Eventually.of_forall fun ψ _ => ?_
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hM0 _ (hqK ε ψ hε.1.le hε.2)
      rw [hxq] at b5 b6
      have he : ‖eψ ψ‖ = 1 := norm_pt_cs ψ
      have n2 : ‖fderiv ℝ v (x + ε • eψ ψ) (eψ ψ)‖ ≤ M :=
        ((fderiv ℝ v _).le_opNorm _).trans (by rw [he, mul_one]; exact b2)
      have n3 : ‖fderiv ℝ (fun y => Phi k x (refl h y)) (x + ε • eψ ψ) (eψ ψ)‖ ≤ M :=
        ((fderiv ℝ _ _).le_opNorm _).trans (by rw [he, mul_one]; exact b3)
      have n5 : ‖fderiv ℝ (bG k) (-(ε • eψ ψ)) (-eψ ψ)‖ ≤ M :=
        ((fderiv ℝ _ _).le_opNorm _).trans (by rw [norm_neg, he, mul_one]; exact b5)
      have hM0' : 0 ≤ M := (norm_nonneg _).trans b1
      refine (bound_aux _ _ _ _ _ _ _ _ ε hε.1.le).trans ?_
      have hε1 : ε ≤ 1 := hε.2.trans hr01
      have hε0 : 0 ≤ ε := hε.1.le
      have t1 : ‖((ε : ℂ) * ((aR' k ε * lR ε + aR k ε * lR' ε : ℝ) : ℂ))‖ +
          ε * ‖fderiv ℝ (bG k) (-(ε • eψ ψ)) (-eψ ψ)‖ +
          ε * ‖fderiv ℝ (fun y => Phi k x (refl h y)) (x + ε • eψ ψ) (eψ ψ)‖ ≤ BR + M + M := by
        have := hR.le
        gcongr
        · nlinarith [norm_nonneg (fderiv ℝ (bG k) (-(ε • eψ ψ)) (-eψ ψ))]
        · nlinarith [norm_nonneg (fderiv ℝ (fun y => Phi k x (refl h y)) (x + ε • eψ ψ) (eψ ψ))]
      have t2 : ‖((ε : ℂ) * ((aR k ε * lR ε : ℝ) : ℂ))‖ + ε * ‖bG k (-(ε • eψ ψ))‖ +
          ε * ‖Phi k x (refl h (x + ε • eψ ψ))‖ ≤ BA + M + M := by
        have := hA.le
        gcongr
        · nlinarith [norm_nonneg (bG k (-(ε • eψ ψ)))]
        · nlinarith [norm_nonneg (Phi k x (refl h (x + ε • eψ ψ)))]
      have hpos1 : 0 ≤ ‖((ε : ℂ) * ((aR' k ε * lR ε + aR k ε * lR' ε : ℝ) : ℂ))‖ +
          ε * ‖fderiv ℝ (bG k) (-(ε • eψ ψ)) (-eψ ψ)‖ +
          ε * ‖fderiv ℝ (fun y => Phi k x (refl h y)) (x + ε • eψ ψ) (eψ ψ)‖ := by positivity
      have hpos2 : 0 ≤ ‖((ε : ℂ) * ((aR k ε * lR ε : ℝ) : ℂ))‖ + ε * ‖bG k (-(ε • eψ ψ))‖ +
          ε * ‖Phi k x (refl h (x + ε • eψ ψ))‖ := by positivity
      exact add_le_add (mul_le_mul b1 t1 hpos1 hM0') (mul_le_mul t2 n2 (norm_nonneg _)
        (by linarith [norm_nonneg ((0 : ℂ))]))
    · refine Filter.Eventually.of_forall fun ψ _ => ?_
      have hq : Tendsto (fun ε : ℝ => x + ε • eψ ψ) (𝓝[>] 0) (𝓝 x) := by
        have : Continuous (fun ε : ℝ => x + ε • eψ ψ) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have := this.tendsto 0
        simp only [zero_smul, add_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hs : Tendsto (fun ε : ℝ => -(ε • eψ ψ)) (𝓝[>] 0) (𝓝 0) := by
        have : Continuous (fun ε : ℝ => -(ε • eψ ψ)) := (continuous_id.smul continuous_const).neg
        have := this.tendsto 0
        simp only [zero_smul, neg_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hεc : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[>] 0) (𝓝 0) := by
        have := Complex.continuous_ofReal.tendsto 0
        rw [Complex.ofReal_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      have hxU : x ∈ U' := hKx' x (Metric.mem_closedBall_self hr0.le)
      have l1 := (hvc.continuousAt (hO.mem_nhds hxO)).tendsto.comp hq
      have l2 := ((ContinuousLinearMap.apply ℝ ℂ (eψ ψ)).continuous.tendsto _).comp
        ((hdv.continuousAt (hO.mem_nhds hxO)).tendsto.comp hq)
      have l3 := ((ContinuousLinearMap.apply ℝ ℂ (eψ ψ)).continuous.tendsto _).comp
        ((hdr.continuousAt (hU'.mem_nhds hxU)).tendsto.comp hq)
      have l4 := (hrc.continuousAt (hU'.mem_nhds hxU)).tendsto.comp hq
      have l5 := ((ContinuousLinearMap.apply ℝ ℂ (-eψ ψ)).continuous.tendsto _).comp
        ((hdb.tendsto 0).comp hs)
      have l6 := (hbc.tendsto 0).comp hs
      have := (l1.mul (((R_tendsto k).add (hεc.mul l5)).sub (hεc.mul l3))).sub
        (((A_tendsto k).add (hεc.mul l6)).sub (hεc.mul l4) |>.mul l2)
      convert this using 1
      · have hneg : ∀ L : R2 →L[ℝ] ℂ, (ContinuousLinearMap.apply ℝ ℂ (-eψ ψ)) L = -(L (eψ ψ)) :=
          fun L => by simp
        funext ε
        simp only [Function.comp_apply, hneg]
        simp only [Fn, ContinuousLinearMap.apply_apply, Function.comp_apply, map_neg, ContinuousLinearMap.coe_neg, Pi.neg_apply, ContinuousLinearMap.apply_apply]
      · rw [hcdef]; simp
  have hc : ∫ ψ in (0 : ℝ)..(2 * Real.pi), c = -v x := by
    rw [intervalIntegral.integral_const, Complex.real_smul]
    simp only [c, sub_zero]
    push_cast
    field_simp
  rw [hc] at hmain
  refine hmain.congr' ?_
  filter_upwards [hev] with ε hε
  refine intervalIntegral.integral_congr fun ψ _ => ?_
  exact (integrand_eq k hk h v x ε ψ hε.1.ne' (hKx' _ (hqK ε ψ hε.1.le hε.2))).symm
