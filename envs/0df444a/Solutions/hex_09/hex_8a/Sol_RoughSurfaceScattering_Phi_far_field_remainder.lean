-- Prove2me | solution 1 for RoughSurfaceScattering.Phi_far_field_remainder
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T04:57:23.13554+00:00
-- url     : https://prove2.me/submissions/2075e35c-9990-47dd-aced-797f4cccc392

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_d4.hex_02.Thm_RoughSurfaceScattering_phi_decay
import Theorems.hex_26.hex_06.Thm_RoughSurfaceScattering_besselJ0_asymptotics
import Theorems.hex_b5.hex_5c.Thm_RoughSurfaceScattering_besselY0_asymptotics
import Theorems.hex_1f.hex_da.Thm_RoughSurfaceScattering_hankel01_outgoing

open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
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


noncomputable def Pser (c : ℕ → ℝ) (s : ℝ) : ℝ := ∑' m, c m * s ^ m

def Entire (c : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 ≤ r → Summable fun m => |c m| * r ^ m

def Dco (c : ℕ → ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) * c (m + 1)

def Sh (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => c m

lemma Entire.summable {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : Summable fun m => c m * s ^ m :=
  Summable.of_norm_bounded (hc |s| (abs_nonneg _)) fun m => by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]

lemma Entire.dco {c : ℕ → ℝ} (hc : Entire c) : Entire (Dco c) := by
  intro r hr
  have h := (summable_nat_add_iff 1).mpr (hc (2 * (r + 1)) (by positivity))
  refine h.of_nonneg_of_le (fun m => by positivity) fun m => ?_
  simp only [_root_.Dco]
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
  have h1 : ((m : ℝ) + 1) ≤ 2 ^ (m + 1) := by
    have := Nat.lt_two_pow_self (n := m + 1)
    exact_mod_cast this.le
  have h2 : r ^ m ≤ (r + 1) ^ (m + 1) :=
    (pow_le_pow_left₀ hr (by linarith) m).trans (pow_le_pow_right₀ (by linarith) (by omega))
  calc ((m : ℝ) + 1) * |c (m + 1)| * r ^ m = |c (m + 1)| * (((m : ℝ) + 1) * r ^ m) := by ring
    _ ≤ |c (m + 1)| * (2 ^ (m + 1) * (r + 1) ^ (m + 1)) := by gcongr
    _ = |c (m + 1)| * (2 * (r + 1)) ^ (m + 1) := by rw [mul_pow]

lemma Entire.sh {c : ℕ → ℝ} (hc : Entire c) : Entire (Sh c) := by
  intro r hr
  rw [← summable_nat_add_iff 1]
  refine ((hc r hr).mul_left r).congr fun m => ?_
  simp only [_root_.Sh, pow_succ]; ring

lemma mul_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) : s * Pser c s = Pser (Sh c) s := by
  unfold Pser
  rw [(hc.sh.summable s).tsum_eq_zero_add, ← tsum_mul_left]
  simp only [Sh, zero_mul, zero_add]
  congr 1; funext m; ring

lemma hasDerivAt_Pser {c : ℕ → ℝ} (hc : Entire c) (s : ℝ) :
    HasDerivAt (Pser c) (Pser (Dco c) s) s := by
  set R := |s| + 1
  have hR : 0 < R := by positivity
  have hsum : Summable fun m => |c m| * ((m : ℝ) * R ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine (hc.dco R hR.le).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (m : ℝ) + 1)]
    push_cast; ring
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun m y => c m * y ^ m)
    (g' := fun m y => c m * ((m : ℝ) * y ^ (m - 1))) hsum isOpen_ball (convex_ball 0 R).isPreconnected
    (fun m y _ => (hasDerivAt_pow m y).const_mul (c m))
    (fun m y hy => by
      rw [mem_ball, dist_zero_right] at hy
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, Nat.abs_cast]
      gcongr
      exact hy.le)
    (mem_ball_self hR) (hc.summable 0)
    (by rw [mem_ball, dist_zero_right, Real.norm_eq_abs]; linarith)
  have hs' : Summable fun m => c m * ((m : ℝ) * s ^ (m - 1)) := by
    rw [← summable_nat_add_iff 1]
    refine ((hc.dco).summable s).congr fun m => ?_
    simp only [Dco, Nat.add_sub_cancel]; push_cast; ring
  have e : (∑' m, c m * ((m : ℝ) * s ^ (m - 1))) = Pser (Dco c) s := by
    rw [hs'.tsum_eq_zero_add]
    simp only [Pser, Dco, Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.add_sub_cancel]
    congr 1; funext m; push_cast; ring
  rw [← e]; exact h

lemma entire_of_le (c : ℕ → ℝ) (h : ∀ m, |c m| ≤ 1 / (m.factorial : ℝ)) : Entire c := by
  intro r hr
  refine (Real.summable_pow_div_factorial r).of_nonneg_of_le (fun m => by positivity) fun m => ?_
  calc |c m| * r ^ m ≤ 1 / (m.factorial : ℝ) * r ^ m := by gcongr; exact h m
    _ = r ^ m / m.factorial := by ring

lemma entire_cJ : Entire cJ := entire_of_le cJ abs_cJ_le

lemma entire_cS : Entire cS := by
  refine entire_of_le cS fun m => ?_
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  have hH := harmonic_le_self (m + 1)
  have hH0 := harmonic_nonneg' (m + 1)
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [cS, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hH0,
    abs_of_pos (by positivity), hfs]
  push_cast at hH
  have h1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr m.factorial_ne_zero
  rw [div_le_div_iff₀ (by positivity) hf]
  have : (harmonic (m + 1) : ℝ) * m.factorial ≤ ((m : ℝ) + 1) * m.factorial :=
    mul_le_mul_of_nonneg_right hH (by positivity)
  have hX : (1 : ℝ) ≤ ((m : ℝ) + 1) * m.factorial := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hX (by linarith : (0:ℝ) ≤ ((m : ℝ) + 1) * m.factorial)]

/-- Bessel ODE for `P_J`: `(s P_J')' = -P_J`. -/
lemma coeff_J (m : ℕ) : Dco (Sh (Dco cJ)) m = -cJ m := by
  simp only [Dco, Sh, cJ]
  have hfs : ((m + 1).factorial : ℝ) = (m + 1) * m.factorial := by
    push_cast [Nat.factorial_succ]; ring
  have hf : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  push_cast
  rw [hfs, pow_succ]
  field_simp

/-- the `Y₀` series part: `(s Q')' + Q = -P_J'` with `Q = Sh cS` -/
lemma coeff_S (m : ℕ) : Dco (Sh (Dco (Sh cS))) m = -(Sh cS m) - Dco cJ m := by
  cases m with
  | zero =>
    simp [Dco, Sh, cS, cJ, harmonic]
  | succ n =>
    simp only [Dco, Sh, cS, cJ]
    have hf1 : ((n + 1 + 1).factorial : ℝ) = (n + 2) * (n + 1).factorial := by
      push_cast [Nat.factorial_succ]; ring
    have hf : (0 : ℝ) < (n + 1).factorial := by exact_mod_cast (n + 1).factorial_pos
    have hH : (harmonic (n + 1 + 1) : ℝ) = harmonic (n + 1) + 1 / ((n : ℝ) + 2) := by
      rw [harmonic_succ]; push_cast; ring
    rw [hH, hf1]
    push_cast
    field_simp
    ring


/-- `Δ (G ∘ |· - z|²) = 4 (t G'(t))'` at `t = |x - z|²`. -/
lemma lap_radial (G G1 : ℝ → ℝ) (z x : R2) (d : ℝ)
    (hG : ∀ᶠ t in 𝓝 (‖x - z‖ ^ 2), HasDerivAt G (G1 t) t)
    (hG1 : DifferentiableAt ℝ G1 (‖x - z‖ ^ 2))
    (hd : HasDerivAt (fun t => t * G1 t) d (‖x - z‖ ^ 2)) :
    Laplacian.laplacian (fun y : R2 => G (‖y - z‖ ^ 2)) x = 4 * d := by
  set N : R2 → ℝ := fun y => ‖y - z‖ ^ 2 with hNdef
  have hN : ∀ y, HasFDerivAt N (2 • innerSL ℝ (y - z)) y := fun y =>
    (((hasFDerivAt_id y).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
  set g2 := deriv G1 (N x)
  have hg2 : HasDerivAt G1 g2 (N x) := hG1.hasDerivAt
  have hd' : d = G1 (N x) + N x * g2 := by
    have := (hasDerivAt_id (N x)).mul hg2
    simp only [id, one_mul] at this
    exact hd.unique this
  set T : R2 → (R2 →L[ℝ] ℝ) := fun y => G1 (N y) • (2 • innerSL ℝ (y - z)) with hT
  have hev : ∀ᶠ y in 𝓝 x, HasDerivAt G (G1 (N y)) (N y) :=
    ((hN x).continuousAt.eventually hG)
  have hfd : fderiv ℝ (fun y => G (N y)) =ᶠ[𝓝 x] T := by
    filter_upwards [hev] with y hy
    exact (hy.comp_hasFDerivAt y (hN y)).fderiv
  have hc : HasFDerivAt (fun y => G1 (N y)) (g2 • (2 • innerSL ℝ (x - z))) x :=
    hg2.comp_hasFDerivAt x (hN x)
  have hlin := (((innerSL ℝ (E := R2)).hasFDerivAt (x := x - z)).comp x
    ((hasFDerivAt_id x).sub_const z)).const_smul 2
  have hTd := hc.smul hlin
  have hTd' : HasFDerivAt T (G1 (N x) • (2 • (innerSL ℝ (E := R2)).comp (ContinuousLinearMap.id ℝ R2)) +
      (g2 • (2 • innerSL ℝ (x - z))).smulRight (2 • innerSL ℝ (x - z))) x := hTd
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 2) ℝ)]
  simp only [iteratedFDeriv_two_apply]
  rw [show (fun y : R2 => G (‖y - z‖ ^ 2)) = fun y => G (N y) from rfl, hfd.fderiv_eq, hTd'.fderiv]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_coe, EuclideanSpace.basisFun_apply]
  have hNx : N x = (x - z) 0 ^ 2 + (x - z) 1 ^ 2 := by
    simp only [hNdef, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  simp [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] 
  rw [hd', hNx]
  simp only [PiLp.sub_apply]
  ring


noncomputable def PJ1 : ℝ → ℝ := Pser (Dco cJ)
noncomputable def Qs : ℝ → ℝ := Pser (Sh cS)
noncomputable def Q1 : ℝ → ℝ := Pser (Dco (Sh cS))

lemma Pser_neg (c : ℕ → ℝ) (s : ℝ) : Pser (fun m => -c m) s = -Pser c s := by
  unfold Pser; rw [← tsum_neg]; congr 1; funext m; ring

lemma hasDerivAt_PJ (s : ℝ) : HasDerivAt PJ (PJ1 s) s := hasDerivAt_Pser entire_cJ s
lemma hasDerivAt_PJ1 (s : ℝ) : HasDerivAt PJ1 (Pser (Dco (Dco cJ)) s) s :=
  hasDerivAt_Pser entire_cJ.dco s
lemma hasDerivAt_Qs (s : ℝ) : HasDerivAt Qs (Q1 s) s := hasDerivAt_Pser entire_cS.sh s
lemma hasDerivAt_Q1 (s : ℝ) : HasDerivAt Q1 (Pser (Dco (Dco (Sh cS))) s) s :=
  hasDerivAt_Pser entire_cS.sh.dco s

lemma thetaJ (s : ℝ) : HasDerivAt (fun s => s * PJ1 s) (-PJ s) s := by
  have e : (fun s => s * PJ1 s) = Pser (Sh (Dco cJ)) := funext fun s => mul_Pser entire_cJ.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cJ.dco.sh s
  have e2 : Pser (Dco (Sh (Dco cJ))) s = -PJ s := by
    rw [show Dco (Sh (Dco cJ)) = fun m => -cJ m from funext coeff_J, Pser_neg]; rfl
  rwa [e2] at h

lemma thetaQ (s : ℝ) : HasDerivAt (fun s => s * Q1 s) (-Qs s - PJ1 s) s := by
  have e : (fun s => s * Q1 s) = Pser (Sh (Dco (Sh cS))) :=
    funext fun s => mul_Pser entire_cS.sh.dco s
  rw [e]
  have h := hasDerivAt_Pser entire_cS.sh.dco.sh s
  have e2 : Pser (Dco (Sh (Dco (Sh cS)))) s = -Qs s - PJ1 s := by
    rw [show Dco (Sh (Dco (Sh cS))) = fun m => -(Sh cS m) - Dco cJ m from funext coeff_S]
    unfold Pser Qs PJ1 Pser
    rw [← tsum_neg, ← (entire_cS.sh.summable s).neg.tsum_sub (entire_cJ.dco.summable s)]
    congr 1; funext m; ring
  rwa [e2] at h

lemma Qs_eq (s : ℝ) : s * PS s = Qs s := mul_Pser entire_cS s

lemma diff_PJ1 : Differentiable ℝ PJ1 := fun s => (hasDerivAt_PJ1 s).differentiableAt
lemma diff_Q1 : Differentiable ℝ Q1 := fun s => (hasDerivAt_Q1 s).differentiableAt

/-- the real radial profiles -/
noncomputable def ell (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * Real.log t
noncomputable def ell1 (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * t⁻¹
noncomputable def Jt (A t : ℝ) : ℝ := PJ (A * t)
noncomputable def J1t (A t : ℝ) : ℝ := A * PJ1 (A * t)
noncomputable def Rt (A t : ℝ) : ℝ := Jt A t * ell t + -(1 / (2 * Real.pi)) * Qs (A * t)
noncomputable def R1t (A t : ℝ) : ℝ :=
  J1t A t * ell t + Jt A t * ell1 t + -(1 / (2 * Real.pi)) * (A * Q1 (A * t))

lemma hasDerivAt_ell (t : ℝ) (ht : t ≠ 0) : HasDerivAt ell (ell1 t) t :=
  (Real.hasDerivAt_log ht).const_mul _

lemma hasDerivAt_Jt (A t : ℝ) : HasDerivAt (Jt A) (J1t A t) t := by
  have := (hasDerivAt_PJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  exact this.congr_deriv (by simp only [J1t]; ring)

lemma hasDerivAt_Rt (A t : ℝ) (ht : t ≠ 0) : HasDerivAt (Rt A) (R1t A t) t := by
  have hQ := (hasDerivAt_Qs (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have := ((hasDerivAt_Jt A t).mul (hasDerivAt_ell t ht)).add (hQ.const_mul (-(1 / (2 * Real.pi))))
  exact this.congr_deriv (by simp only [R1t]; ring)

lemma ode_Jt (A t : ℝ) : HasDerivAt (fun t => t * J1t A t) (-A * Jt A t) t := by
  have h := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have e : (fun t => t * J1t A t) = (fun s => s * PJ1 s) ∘ fun t => A * id t := by
    funext t; simp [J1t]; ring
  rw [e]; exact h.congr_deriv (by simp only [Jt]; ring)

lemma ode_Rt (A t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t * R1t A t) (-A * Rt A t) t := by
  set F : ℝ → ℝ := fun t => ((A * t) * PJ1 (A * t)) * ell t + Jt A t * (-(1 / (4 * Real.pi))) +
    -(1 / (2 * Real.pi)) * ((A * t) * Q1 (A * t))
  have hev : F =ᶠ[𝓝 t] fun t => t * R1t A t := by
    filter_upwards [lt_mem_nhds ht] with u hu
    simp only [F, R1t, J1t, ell1]
    field_simp
  have hθJ := (thetaJ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hθQ := (thetaQ (A * t)).comp t ((hasDerivAt_id t).const_mul A)
  have hF : HasDerivAt F ((-PJ (A * t) * (A * 1)) * ell t + ((A * t) * PJ1 (A * t)) * ell1 t +
      J1t A t * (-(1 / (4 * Real.pi))) +
      -(1 / (2 * Real.pi)) * ((-Qs (A * t) - PJ1 (A * t)) * (A * 1))) t := by
    have := ((hθJ.mul (hasDerivAt_ell t ht.ne')).add
      ((hasDerivAt_Jt A t).mul_const (-(1 / (4 * Real.pi))))).add
      (hθQ.const_mul (-(1 / (2 * Real.pi))))
    simp only [Function.comp_def, id] at this
    exact this
  refine (hF.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  simp only [Rt, Jt, J1t, ell, ell1]
  field_simp
  ring

lemma ode_ell (t : ℝ) (ht : 0 < t) : HasDerivAt (fun t => t * ell1 t) 0 t := by
  refine (hasDerivAt_const t (-(1 / (4 * Real.pi)))).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  simp only [ell1]; field_simp

lemma contDiff_Qs {n : WithTop ℕ∞} : ContDiff ℝ n Qs := by
  have : Qs = fun s => s * PS s := funext fun s => (Qs_eq s).symm
  rw [this]; exact contDiff_id.mul contDiff_PS


lemma contDiffAt_radial (G : ℝ → ℝ) (z x : R2) (hG : ContDiffAt ℝ 2 G (‖x - z‖ ^ 2)) :
    ContDiffAt ℝ 2 (fun y : R2 => G (‖y - z‖ ^ 2)) x :=
  hG.comp x ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt

lemma lap_ofReal (u : R2 → ℝ) (x : R2) (hu : ContDiffAt ℝ 2 u x) :
    Laplacian.laplacian (fun y => ((u y : ℝ) : ℂ)) x = ((Laplacian.laplacian u x : ℝ) : ℂ) := by
  have := hu.laplacian_CLM_comp_left (l := Complex.ofRealCLM)
  simpa [Function.comp_def] using this

theorem phh (k : ℝ) (hk : 0 ≤ k) (z : R2) :
    IsHelmholtzOn {x | x ≠ z} k (fun x => Phi k x z) := by
  intro x hx
  have hx' : x - z ≠ 0 := sub_ne_zero.mpr hx
  set T := ‖x - z‖ ^ 2 with hT
  have hTpos : 0 < T := by positivity
  have hlogc : ContDiffAt ℝ 2 ell T :=
    contDiffAt_const.mul (Real.contDiffAt_log.mpr hTpos.ne')
  have hell_ev : ∀ᶠ t in 𝓝 T, HasDerivAt ell (ell1 t) t := by
    filter_upwards [lt_mem_nhds hTpos] with t ht
    exact hasDerivAt_ell t ht.ne'
  have hell1d : DifferentiableAt ℝ ell1 T :=
    (differentiableAt_const _).mul (differentiableAt_inv hTpos.ne')
  rcases hk.lt_or_eq with hk | hk
  · -- `k > 0`
    set A : ℝ := k ^ 2 / 4
    set β : ℂ := Complex.I / 4 -
      (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
    have hloc : (fun y => Phi k y z) =ᶠ[𝓝 x]
        fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ) + β * ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ) := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
      simp only [bF, Rt, Jt, ell, β, A]
      have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
      rw [htq, ← Qs_eq]
      push_cast
      ring
    rw [(laplacian_congr_nhds hloc).eq_of_nhds, show (fun x => Phi k x z) x = _ from hloc.eq_of_nhds]
    have hJc : ContDiffAt ℝ 2 (Jt A) T :=
      (contDiff_PJ.comp (contDiff_const.mul contDiff_id)).contDiffAt
    have hRc : ContDiffAt ℝ 2 (Rt A) T :=
      (hJc.mul hlogc).add (contDiffAt_const.mul
        (contDiff_Qs.comp (contDiff_const.mul contDiff_id)).contDiffAt)
    have h1 := contDiffAt_radial (Rt A) z x hRc
    have h2 := contDiffAt_radial (Jt A) z x hJc
    have hc1 : ContDiffAt ℝ 2 (fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x h1
    have hc2 : ContDiffAt ℝ 2 (fun y => ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x h2
    have hadd := hc1.laplacian_add (hc2.const_smul β)
    simp only [Pi.add_def, smul_eq_mul] at hadd
    rw [hadd]
    have hsm := laplacian_smul (f := fun y => ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ)) β hc2
    simp only [Pi.smul_def, smul_eq_mul] at hsm
    rw [hsm, lap_ofReal _ x h1, lap_ofReal _ x h2]
    have hR := lap_radial (Rt A) (R1t A) z x (-A * Rt A T)
      (by filter_upwards [lt_mem_nhds hTpos] with t ht; exact hasDerivAt_Rt A t ht.ne')
      (by
        have hlin : DifferentiableAt ℝ (fun t : ℝ => A * t) T :=
          (differentiableAt_const A).mul differentiableAt_id
        have hP := (diff_PJ1 (A * T)).comp T hlin
        have hQ := (diff_Q1 (A * T)).comp T hlin
        have hl := (hasDerivAt_ell T hTpos.ne').differentiableAt
        have hJd := (hasDerivAt_Jt A T).differentiableAt
        exact ((((differentiableAt_const A).mul hP).mul hl).add (hJd.mul hell1d)).add
          ((differentiableAt_const _).mul ((differentiableAt_const A).mul hQ)))
      (ode_Rt A T hTpos)
    have hJ := lap_radial (Jt A) (J1t A) z x (-A * Jt A T)
      (Eventually.of_forall fun t => hasDerivAt_Jt A t)
      ((differentiableAt_const A).mul ((diff_PJ1 (A * T)).comp T
        ((differentiableAt_const A).mul differentiableAt_id)))
      (ode_Jt A T)
    rw [hR, hJ]
    simp only [A]
    push_cast
    ring
  · -- `k = 0`
    subst hk
    have hloc : (fun y => Phi 0 y z) = fun y => ((ell (‖y - z‖ ^ 2) : ℝ) : ℂ) := by
      funext y; rw [phi0_eq]; rfl
    rw [hloc, lap_ofReal _ x (contDiffAt_radial ell z x hlogc),
      lap_radial ell ell1 z x 0 hell_ev hell1d (ode_ell T hTpos)]
    simp


lemma energy_bound (G G1 : ℝ → ℝ) (A : ℝ) (hA : 0 < A) (t0 : ℝ) (ht0 : 0 < t0)
    (hG : ∀ t, 0 < t → HasDerivAt G (G1 t) t) (hG1 : ∀ t, 0 < t → DifferentiableAt ℝ G1 t)
    (hode : ∀ t, 0 < t → HasDerivAt (fun t => t * G1 t) (-A * G t) t) :
    ∃ M, ∀ t, t0 ≤ t → |G t| ≤ M ∧ |G1 t| * Real.sqrt t ≤ M := by
  set E : ℝ → ℝ := fun t => A * G t ^ 2 + t * G1 t ^ 2 with hE
  have hEd : ∀ t, 0 < t → HasDerivAt E (-(G1 t) ^ 2) t := by
    intro t ht
    have hg2 := (hG1 t ht).hasDerivAt
    have hrel : -A * G t = G1 t + t * deriv G1 t := by
      have := (hasDerivAt_id t).mul hg2
      simp only [id, one_mul] at this
      exact (hode t ht).unique this
    have h := (((hG t ht).pow 2).const_mul A).add ((hasDerivAt_id t).mul (hg2.pow 2))
    refine h.congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Pi.pow_apply]
    linear_combination (-2 * G1 t) * hrel
  have hanti : AntitoneOn E (Set.Ici t0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t0) ?_ ?_ ?_
    · exact fun t ht => (hEd t (lt_of_lt_of_le ht0 ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hEd t (lt_trans ht0 ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hEd t (lt_trans ht0 ht)).deriv]
      nlinarith [sq_nonneg (G1 t)]
  refine ⟨Real.sqrt (E t0 / A) + Real.sqrt (E t0), fun t ht => ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le ht0 ht
  have hEt : E t ≤ E t0 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have h1 : A * G t ^ 2 ≤ E t0 := by
    have : 0 ≤ t * G1 t ^ 2 := by positivity
    simp only [hE] at hEt ⊢; linarith
  have h2 : t * G1 t ^ 2 ≤ E t0 := by
    have : 0 ≤ A * G t ^ 2 := by positivity
    simp only [hE] at hEt ⊢; linarith
  constructor
  · have : |G t| ≤ Real.sqrt (E t0 / A) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ hA]; linarith)
    linarith [Real.sqrt_nonneg (E t0)]
  · have : |G1 t| * Real.sqrt t ≤ Real.sqrt (E t0) := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith [Real.sqrt_nonneg (E t0 / A)]

lemma R1t_diff (A t : ℝ) (ht : 0 < t) : DifferentiableAt ℝ (R1t A) t := by
  have hlin : DifferentiableAt ℝ (fun t : ℝ => A * t) t :=
    (differentiableAt_const A).mul differentiableAt_id
  have hP := (diff_PJ1 (A * t)).comp t hlin
  have hQ := (diff_Q1 (A * t)).comp t hlin
  have hl := (hasDerivAt_ell t ht.ne').differentiableAt
  have hJd := (hasDerivAt_Jt A t).differentiableAt
  have hl1 : DifferentiableAt ℝ ell1 t := (differentiableAt_const _).mul (differentiableAt_inv ht.ne')
  exact ((((differentiableAt_const A).mul hP).mul hl).add (hJd.mul hl1)).add
    ((differentiableAt_const _).mul ((differentiableAt_const A).mul hQ))

lemma J1t_diff (A t : ℝ) : DifferentiableAt ℝ (J1t A) t :=
  (differentiableAt_const A).mul ((diff_PJ1 (A * t)).comp t
    ((differentiableAt_const A).mul differentiableAt_id))

theorem pba (k : ℝ) (hk : 0 < k) (z : R2) (d : ℝ) (hd : 0 < d) :
    ∃ C : ℝ, ∀ x : R2, d ≤ ‖x - z‖ →
      ‖Phi k x z‖ ≤ C ∧ ‖fderiv ℝ (fun x' => Phi k x' z) x‖ ≤ C := by
  set A : ℝ := k ^ 2 / 4
  have hA : 0 < A := by positivity
  set β : ℂ := Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
  obtain ⟨MR, hMR⟩ := energy_bound (Rt A) (R1t A) A hA (d ^ 2) (by positivity)
    (fun t ht => hasDerivAt_Rt A t ht.ne') (fun t ht => R1t_diff A t ht) (fun t ht => ode_Rt A t ht)
  obtain ⟨MJ, hMJ⟩ := energy_bound (Jt A) (J1t A) A hA (d ^ 2) (by positivity)
    (fun t _ => hasDerivAt_Jt A t) (fun t _ => J1t_diff A t) (fun t _ => ode_Jt A t)
  have hMR0 : 0 ≤ MR := (abs_nonneg _).trans (hMR (d ^ 2) le_rfl).1
  have hMJ0 : 0 ≤ MJ := (abs_nonneg _).trans (hMJ (d ^ 2) le_rfl).1
  refine ⟨3 * (MR + ‖β‖ * MJ), fun x hx => ?_⟩
  have hxz : x ≠ z := by
    intro h; rw [h, sub_self, norm_zero] at hx; linarith
  set t := ‖x - z‖ ^ 2 with htdef
  have htpos : 0 < t := by have : 0 < ‖x - z‖ := by linarith
                           positivity
  have ht0 : d ^ 2 ≤ t := by rw [htdef]; gcongr
  have hsq : Real.sqrt t = ‖x - z‖ := by rw [htdef, Real.sqrt_sq (norm_nonneg _)]
  have hloc : (fun y => Phi k y z) =ᶠ[𝓝 x]
      fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ) + β * ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ) := by
    filter_upwards [isOpen_ne.mem_nhds hxz] with y hy
    rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
    simp only [bF, Rt, Jt, ell, β, A]
    have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
    rw [htq, ← Qs_eq]
    push_cast
    ring
  obtain ⟨hR1, hR2⟩ := hMR t ht0
  obtain ⟨hJ1, hJ2⟩ := hMJ t ht0
  have hβ := norm_nonneg β
  constructor
  · rw [hloc.eq_of_nhds]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left hJ1 hβ
    nlinarith
  · have hN : ∀ y, HasFDerivAt (fun y : R2 => ‖y - z‖ ^ 2) (2 • innerSL ℝ (y - z)) y := fun y =>
      (((hasFDerivAt_id y).sub_const z).norm_sq).congr_fderiv (by ext v; simp)
    have hRx := (hasDerivAt_Rt A t htpos.ne').comp_hasFDerivAt x (hN x)
    have hJx := (hasDerivAt_Jt A t).comp_hasFDerivAt x (hN x)
    have hsum := (Complex.ofRealCLM.hasFDerivAt.comp x hRx).add
      ((Complex.ofRealCLM.hasFDerivAt.comp x hJx).const_mul β)
    rw [hloc.fderiv_eq]
    have hsum' : HasFDerivAt (fun y => ((Rt A (‖y - z‖ ^ 2) : ℝ) : ℂ) + β * ((Jt A (‖y - z‖ ^ 2) : ℝ) : ℂ))
        (Complex.ofRealCLM.comp (R1t A t • (2 • innerSL ℝ (x - z))) +
          β • Complex.ofRealCLM.comp (J1t A t • (2 • innerSL ℝ (x - z)))) x := hsum
    rw [hsum'.fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.smul_apply, Complex.ofRealCLM_apply, smul_eq_mul, nsmul_eq_mul,
      innerSL_apply_apply, Nat.cast_ofNat]
    have hin := abs_real_inner_le_norm (x - z) v
    have hv := norm_nonneg v
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_mul, abs_two]
    rw [hsq] at hR2 hJ2
    have e1 : |R1t A t| * (2 * |@inner ℝ R2 _ (x - z) v|) ≤ 2 * MR * ‖v‖ := by
      have := mul_le_mul_of_nonneg_left hin (abs_nonneg (R1t A t))
      nlinarith
    have e2 : |J1t A t| * (2 * |@inner ℝ R2 _ (x - z) v|) ≤ 2 * MJ * ‖v‖ := by
      have := mul_le_mul_of_nonneg_left hin (abs_nonneg (J1t A t))
      nlinarith
    have := mul_le_mul_of_nonneg_left e2 hβ
    rw [show |2 * @inner ℝ R2 _ (x - z) v| = 2 * |@inner ℝ R2 _ (x - z) v| by
      rw [abs_mul, abs_two]]
    nlinarith [mul_nonneg hMR0 hv, mul_nonneg (mul_nonneg hβ hMJ0) hv]


lemma decay_profile (G G1 : ℝ → ℝ) (A : ℝ) (hA : 0 < A)
    (hG : ∀ t, 0 < t → HasDerivAt G (G1 t) t)
    (hG1 : ∀ t, 0 < t → HasDerivAt G1 ((-A * G t - G1 t) / t) t) :
    ∃ M, ∀ t, 1 ≤ t → |G t| ≤ M * t ^ (-(1 / 4 : ℝ)) ∧
      |G1 t| * Real.sqrt t ≤ M * t ^ (-(1 / 4 : ℝ)) := by
  set g : ℝ → ℝ := fun r => G (r ^ 2)
  set g1 : ℝ → ℝ := fun r => 2 * r * G1 (r ^ 2)
  have hg : ∀ r, 0 < r → HasDerivAt g (g1 r) r := by
    intro r hr
    have := (hG (r ^ 2) (by positivity)).comp r (hasDerivAt_pow 2 r)
    refine this.congr_deriv ?_
    simp only [g1, Nat.cast_ofNat, pow_one]; ring
  have hg1 : ∀ r, 0 < r → HasDerivAt g1 (-(g1 r) / r - 4 * A * g r) r := by
    intro r hr
    have h1 := (hG1 (r ^ 2) (by positivity)).comp r (hasDerivAt_pow 2 r)
    have h2 := ((hasDerivAt_id r).const_mul 2).mul h1
    refine h2.congr_deriv ?_
    simp only [g1, g, id, Nat.cast_ofNat, pow_one, Function.comp_def]
    field_simp
    ring
  set u : ℝ → ℝ := fun r => Real.sqrt r * g r
  set u1 : ℝ → ℝ := fun r => g r / (2 * Real.sqrt r) + Real.sqrt r * g1 r
  have hsq : ∀ r, 0 < r → HasDerivAt Real.sqrt (1 / (2 * Real.sqrt r)) r := fun r hr => by
    simpa using Real.hasDerivAt_sqrt hr.ne'
  have hu : ∀ r, 0 < r → HasDerivAt u (u1 r) r := by
    intro r hr
    have := (hsq r hr).mul (hg r hr)
    refine this.congr_deriv ?_
    simp only [u1]; ring
  have hu1 : ∀ r, 0 < r → HasDerivAt u1 (-(4 * A + 1 / (4 * r ^ 2)) * u r) r := by
    intro r hr
    have hs := Real.sqrt_pos.mpr hr
    have hss : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
    have h1 := (hg r hr).div ((hsq r hr).const_mul 2) (by positivity)
    have h2 := (hsq r hr).mul (hg1 r hr)
    refine (h1.add h2).congr_deriv ?_
    simp only [u, u1]
    field_simp
    have h2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    have h4 : Real.sqrt r ^ 4 = r ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, h2]
    rw [h4, h2]
    ring
  set E : ℝ → ℝ := fun r => u1 r ^ 2 + (4 * A + 1 / (4 * r ^ 2)) * u r ^ 2
  have hE : ∀ r, 0 < r → HasDerivAt E (-(u r ^ 2) / (2 * r ^ 3)) r := by
    intro r hr
    have hc : HasDerivAt (fun r : ℝ => 4 * A + 1 / (4 * r ^ 2)) (-(1 / (2 * r ^ 3))) r := by
      have := ((hasDerivAt_pow 2 r).const_mul 4).inv (by positivity)
      have h := this.const_add (4 * A)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
      · field_simp; ring
      · filter_upwards with s; simp [one_div]
    have := ((hu1 r hr).pow 2).add (hc.mul ((hu r hr).pow 2))
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat, Pi.pow_apply]
    field_simp
    ring
  have hanti : AntitoneOn E (Set.Ici 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · exact fun r hr => (hE r (lt_of_lt_of_le one_pos hr)).continuousAt.continuousWithinAt
    · intro r hr; rw [interior_Ici] at hr
      exact (hE r (lt_trans one_pos hr)).differentiableAt.differentiableWithinAt
    · intro r hr; rw [interior_Ici] at hr
      have hr0 : 0 < r := lt_trans one_pos hr
      rw [(hE r hr0).deriv]
      have : 0 ≤ u r ^ 2 / (2 * r ^ 3) := by positivity
      rw [neg_div]; linarith
  set E1 := E 1
  have hE1 : 0 ≤ E1 := by simp only [E1, E]; positivity
  set Mu := Real.sqrt (E1 / (4 * A))
  refine ⟨Mu + (Real.sqrt E1 + Mu / 2) / 2, fun t ht => ?_⟩
  set r := Real.sqrt t with hrdef
  have hr1 : 1 ≤ r := by rw [hrdef, Real.one_le_sqrt]; exact ht
  have hr0 : 0 < r := by linarith
  have hrr : r * r = t := Real.mul_self_sqrt (by linarith)
  have hEr : E r ≤ E1 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hr1) hr1
  have hb1 : 4 * A * u r ^ 2 ≤ E1 := by
    have : 0 ≤ u1 r ^ 2 + 1 / (4 * r ^ 2) * u r ^ 2 := by positivity
    simp only [E] at hEr; nlinarith
  have hb2 : u1 r ^ 2 ≤ E1 := by
    have : 0 ≤ (4 * A + 1 / (4 * r ^ 2)) * u r ^ 2 := by positivity
    simp only [E] at hEr; linarith
  have hu_b : |u r| ≤ Mu := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hu1_b : |u1 r| ≤ Real.sqrt E1 := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hb2
  have hsr : Real.sqrt r = t ^ (1 / 4 : ℝ) := by
    rw [hrdef, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]; norm_num
  have hsrp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have htm : t ^ (-(1 / 4 : ℝ)) = 1 / Real.sqrt r := by
    rw [Real.rpow_neg (by linarith), hsr]; exact (one_div _).symm
  have hgt : G t = g r := by simp only [g]; rw [hrdef, Real.sq_sqrt (by linarith)]
  have hg1t : G1 t * Real.sqrt t = g1 r / 2 := by
    simp only [g1]; rw [hrdef, Real.sq_sqrt (by linarith)]; ring
  have hgr : |g r| ≤ Mu / Real.sqrt r := by
    rw [le_div_iff₀ hsrp]
    have : |u r| = Real.sqrt r * |g r| := by
      simp only [u]; rw [abs_mul, abs_of_pos hsrp]
    linarith
  have hMu : 0 ≤ Mu := Real.sqrt_nonneg _
  have hs1 : 1 ≤ Real.sqrt r := by rw [Real.one_le_sqrt]; exact hr1
  rw [htm, hgt]
  constructor
  · calc |g r| ≤ Mu / Real.sqrt r := hgr
      _ ≤ (Mu + (Real.sqrt E1 + Mu / 2) / 2) * (1 / Real.sqrt r) := by
          rw [div_eq_mul_one_div]
          gcongr
          have : 0 ≤ (Real.sqrt E1 + Mu / 2) / 2 := by positivity
          linarith
  · rw [show |G1 t| * Real.sqrt t = |G1 t * Real.sqrt t| by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg t)], hg1t]
    have hu1e : g1 r = (u1 r - g r / (2 * Real.sqrt r)) / Real.sqrt r := by
      simp only [u1]; field_simp; ring
    have h2 : |g r / (2 * Real.sqrt r)| ≤ Mu / 2 := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.sqrt r), div_le_div_iff₀
        (by positivity) (by norm_num)]
      have := hgr; rw [le_div_iff₀ hsrp] at this
      nlinarith [mul_le_mul_of_nonneg_left hs1 (abs_nonneg (g r)), mul_le_mul_of_nonneg_left hs1 hMu]
    rw [hu1e, abs_div, abs_div, abs_of_pos hsrp, abs_two]
    have h3 : |u1 r - g r / (2 * Real.sqrt r)| ≤ Real.sqrt E1 + Mu / 2 :=
      (abs_sub _ _).trans (add_le_add hu1_b h2)
    calc |u1 r - g r / (2 * Real.sqrt r)| / Real.sqrt r / 2 ≤
        (Real.sqrt E1 + Mu / 2) / Real.sqrt r / 2 := by gcongr
      _ ≤ (Mu + (Real.sqrt E1 + Mu / 2) / 2) * (1 / Real.sqrt r) := by
          rw [div_div, mul_one_div, div_le_div_iff₀ (by positivity) hsrp]
          nlinarith [Real.sqrt_nonneg E1]


noncomputable def Qp (k : ℝ) (t : ℝ) : ℂ :=
  (Rt (k ^ 2 / 4) t : ℂ) + (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (Jt (k ^ 2 / 4) t : ℂ)

noncomputable def Qp1 (k : ℝ) (t : ℝ) : ℂ :=
  (R1t (k ^ 2 / 4) t : ℂ) + (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (J1t (k ^ 2 / 4) t : ℂ)

lemma phi_eq_Qp (k : ℝ) (hk : 0 < k) (y z : R2) (hy : y ≠ z) :
    Phi k y z = Qp k (‖y - z‖ ^ 2) := by
  rw [phi_decomp k hk y z hy, aF_eq, phi0_eq]
  simp only [Qp, bF, Rt, Jt, ell]
  have htq : tq k (y - z) = k ^ 2 / 4 * ‖y - z‖ ^ 2 := by unfold tq; ring
  rw [htq, ← Qs_eq]
  push_cast
  ring

lemma hasDerivAt_Qp (k t : ℝ) (ht : t ≠ 0) : HasDerivAt (Qp k) (Qp1 k t) t := by
  have h := ((hasDerivAt_Rt (k ^ 2 / 4) t ht).ofReal_comp).add
    (((hasDerivAt_Jt (k ^ 2 / 4) t).ofReal_comp).const_mul (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)))
  exact h


/-- the kernel of the radiation condition, explicitly -/
lemma dPhi_dy2_eq (k : ℝ) (hk : 0 < k) (x : R2) (h t : ℝ) (hx : x 1 < h) :
    dPhi_dy2 k x (pt t h) = 2 * ((h - x 1 : ℝ) : ℂ) * Qp1 k ((x 0 - t) ^ 2 + (x 1 - h) ^ 2) := by
  unfold dPhi_dy2
  have hpt0 : (pt t h) 0 = t := by simp [pt]
  have hpt1 : (pt t h) 1 = h := by simp [pt]
  rw [hpt0, hpt1]
  set ρ : ℝ → ℝ := fun s => (x 0 - t) ^ 2 + (x 1 - s) ^ 2
  have hρ : ∀ s, ‖x - pt t s‖ ^ 2 = ρ s := fun s => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [pt, ρ, sq_abs]
  have hρpos : 0 < ρ h := by simp only [ρ]; nlinarith [sq_nonneg (x 0 - t), sq_pos_of_pos (sub_pos.mpr hx)]
  have hne : ∀ s, x 1 < s → x ≠ pt t s := fun s hs heq => by
    have := congrArg (fun y : R2 => y 1) heq
    simp [pt] at this; linarith
  have hev : (fun s => Phi k x (pt t s)) =ᶠ[𝓝 h] fun s => Qp k (ρ s) := by
    filter_upwards [lt_mem_nhds hx] with s hs
    rw [phi_eq_Qp k hk x (pt t s) (hne s hs), hρ]
  rw [hev.deriv_eq]
  have hρd : HasDerivAt ρ (2 * (h - x 1)) h := by
    have := ((hasDerivAt_const h (x 1)).sub (hasDerivAt_id h)).pow 2 |>.const_add ((x 0 - t) ^ 2)
    refine this.congr_deriv ?_
    simp; ring
  have hc := (hasDerivAt_Qp k (ρ h) hρpos.ne').scomp h hρd
  have e : (fun s => Qp k (ρ s)) = Qp k ∘ ρ := rfl
  rw [e, hc.deriv, Complex.real_smul]
  push_cast
  ring

lemma Qp1_bound (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, ∀ ρ : ℝ, 1 ≤ ρ → ‖Qp1 k ρ‖ ≤ C * ρ ^ (-(3 / 4 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := phi_decay k hk
  refine ⟨C0 / 2, fun ρ hρ => ?_⟩
  set r := Real.sqrt ρ with hrdef
  have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr hρ
  have hr0 : 0 < r := by linarith
  have hrr : r ^ 2 = ρ := Real.sq_sqrt (by linarith)
  set y : R2 := EuclideanSpace.single 0 r
  have hy : ‖y - 0‖ = r := by
    rw [sub_zero, EuclideanSpace.norm_single, Real.norm_eq_abs, abs_of_pos hr0]
  have hy0 : y ≠ 0 := fun h => by rw [h, sub_zero, norm_zero] at hy; linarith
  obtain ⟨-, hgrad⟩ := hC0 0 y (by rw [hy]; exact hr1)
  rw [hy] at hgrad
  -- the derivative in the radial direction
  have hloc : (fun y' => Phi k y' 0) =ᶠ[𝓝 y] fun y' => Qp k (‖y' - 0‖ ^ 2) := by
    filter_upwards [isOpen_ne.mem_nhds hy0] with w hw
    exact phi_eq_Qp k hk w 0 hw
  have hN : HasFDerivAt (fun y' : R2 => ‖y' - 0‖ ^ 2) (2 • innerSL ℝ (y - 0)) y :=
    (((hasFDerivAt_id y).sub_const 0).norm_sq).congr_fderiv (by ext v; simp)
  have hPx : HasDerivAt (Qp k) (Qp1 k (‖y - 0‖ ^ 2)) ((fun y' : R2 => ‖y' - 0‖ ^ 2) y) :=
    hasDerivAt_Qp k _ (by rw [hy]; positivity)
  have hF := hPx.hasFDerivAt.comp y hN
  have hF' : HasFDerivAt (fun y' => Qp k (‖y' - 0‖ ^ 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Qp1 k (‖y - 0‖ ^ 2))).comp
        (2 • innerSL ℝ (y - 0))) y := hF
  set u : R2 := r⁻¹ • (y - 0)
  have hu : ‖u‖ = 1 := by
    simp only [u, norm_smul, hy, Real.norm_eq_abs, abs_inv, abs_of_pos hr0]; field_simp
  have hval : fderiv ℝ (fun y' => Phi k y' 0) y u = ((2 * r : ℝ) : ℂ) * Qp1 k ρ := by
    rw [hloc.fderiv_eq, hF'.fderiv]
    simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, u]
    rw [hy, hrr]
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, inner_smul_right,
      real_inner_self_eq_norm_sq, hy, nsmul_eq_mul]
    rw [Complex.real_smul]
    congr 1
    push_cast
    field_simp
  have hle : ‖fderiv ℝ (fun y' => Phi k y' 0) y u‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [hu, mul_one]; exact hgrad
  rw [hval, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  have hr32 : r ^ (-(1 / 2 : ℝ)) / (2 * r) = ρ ^ (-(3 / 4 : ℝ)) / 2 := by
    rw [hrdef, Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
    have hρ0 : 0 < ρ := by linarith
    rw [show (1 / 2 : ℝ) * -(1 / 2) = -(3 / 4) + 1 / 2 by norm_num, Real.rpow_add hρ0]
    have : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ0 _
    field_simp
  have : ‖Qp1 k ρ‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) / (2 * r) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  calc ‖Qp1 k ρ‖ ≤ C0 * r ^ (-(1 / 2 : ℝ)) / (2 * r) := this
    _ = C0 * (r ^ (-(1 / 2 : ℝ)) / (2 * r)) := by ring
    _ = C0 / 2 * ρ ^ (-(3 / 4 : ℝ)) := by rw [hr32]; ring


namespace DPLF

lemma dPhi_dy2_eq_up (k : ℝ) (hk : 0 < k) (x : R2) (h t : ℝ) (hx : h < x 1) :
    dPhi_dy2 k x (pt t h) = 2 * ((h - x 1 : ℝ) : ℂ) * Qp1 k ((x 0 - t) ^ 2 + (x 1 - h) ^ 2) := by
  unfold dPhi_dy2
  have hpt0 : (pt t h) 0 = t := by simp [pt]
  have hpt1 : (pt t h) 1 = h := by simp [pt]
  rw [hpt0, hpt1]
  set ρ : ℝ → ℝ := fun s => (x 0 - t) ^ 2 + (x 1 - s) ^ 2
  have hρ : ∀ s, ‖x - pt t s‖ ^ 2 = ρ s := fun s => by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
    simp [pt, ρ, sq_abs]
  have hρpos : 0 < ρ h := by
    simp only [ρ]; nlinarith [sq_nonneg (x 0 - t), sq_pos_of_pos (sub_pos.mpr hx)]
  have hne : ∀ s, s < x 1 → x ≠ pt t s := fun s hs heq => by
    have := congrArg (fun y : R2 => y 1) heq
    simp [pt] at this; linarith
  have hev : (fun s => Phi k x (pt t s)) =ᶠ[𝓝 h] fun s => Qp k (ρ s) := by
    filter_upwards [gt_mem_nhds hx] with s hs
    rw [phi_eq_Qp k hk x (pt t s) (hne s hs), hρ]
  rw [hev.deriv_eq]
  have hρd : HasDerivAt ρ (2 * (h - x 1)) h := by
    have := ((hasDerivAt_const h (x 1)).sub (hasDerivAt_id h)).pow 2 |>.const_add ((x 0 - t) ^ 2)
    refine this.congr_deriv ?_
    simp; ring
  have hc := (hasDerivAt_Qp k (ρ h) hρpos.ne').scomp h hρd
  have e : (fun s => Qp k (ρ s)) = Qp k ∘ ρ := rfl
  rw [e, hc.deriv, Complex.real_smul]
  push_cast
  ring

lemma Qp1_cont (k : ℝ) : ContinuousOn (Qp1 k) (Set.Ioi 0) := by
  intro t ht
  have ht0 : 0 < t := ht
  refine ContinuousAt.continuousWithinAt ?_
  have h1 := (R1t_diff (k ^ 2 / 4) t ht0).continuousAt
  have h2 := (J1t_diff (k ^ 2 / 4) t).continuousAt
  exact (Complex.continuous_ofReal.continuousAt.comp h1).add
    (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp h2))

end DPLF


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PDY

noncomputable def c4 (k : ℝ) : ℂ := ((k ^ 2 / 4 : ℝ) : ℂ)
noncomputable def Q2 (k t : ℝ) : ℂ := (-(1 : ℂ) * Qp1 k t - c4 k * Qp k t) / (t : ℂ)
noncomputable def Q3 (k t : ℝ) : ℂ := (-(2 : ℂ) * Q2 k t - c4 k * Qp1 k t) / (t : ℂ)
noncomputable def Q4 (k t : ℝ) : ℂ := (-(3 : ℂ) * Q3 k t - c4 k * Q2 k t) / (t : ℂ)

lemma ode_Q (k t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun t : ℝ => (t : ℂ) * Qp1 k t) (-(c4 k) * Qp k t) t := by
  set β : ℂ := Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)
  have h := ((ode_Rt (k ^ 2 / 4) t ht).ofReal_comp).add
    (((ode_Jt (k ^ 2 / 4) t).ofReal_comp).const_mul β)
  have e : (fun t : ℝ => (t : ℂ) * Qp1 k t) =
      fun t => ((t * R1t (k ^ 2 / 4) t : ℝ) : ℂ) + β * ((t * J1t (k ^ 2 / 4) t : ℝ) : ℂ) := by
    funext t; simp only [Qp1, β]; push_cast; ring
  rw [e]
  refine h.congr_deriv ?_
  simp only [Qp, β, c4]; push_cast; ring

lemma hasDerivAt_ofReal_id (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

lemma dQ1 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Qp1 k) (Q2 k t) t := by
  have h := (ode_Q k t ht).div (hasDerivAt_ofReal_id t) (by exact_mod_cast ht.ne')
  have hev : (fun s : ℝ => (s : ℂ) * Qp1 k s / (s : ℂ)) =ᶠ[𝓝 t] Qp1 k := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    field_simp
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Q2]; field_simp; ring

lemma step (k t : ℝ) (ht : 0 < t) (μ : ℂ) (u v : ℝ → ℂ) (u' v' : ℂ)
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s : ℝ => (-μ * u s - c4 k * v s) / (s : ℂ))
      (((-μ * u' - c4 k * v') - (-μ * u t - c4 k * v t) / (t : ℂ)) / (t : ℂ)) t := by
  have h := ((hu.const_mul (-μ)).sub (hv.const_mul (c4 k))).div (hasDerivAt_ofReal_id t)
    (by exact_mod_cast ht.ne')
  refine h.congr_deriv ?_
  have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Pi.sub_apply]
  field_simp

lemma dQ2 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Q2 k) (Q3 k t) t := by
  have h := step k t ht 1 (Qp1 k) (Qp k) _ _ (dQ1 k t ht) (hasDerivAt_Qp k t ht.ne')
  have e : (fun s : ℝ => (-(1 : ℂ) * Qp1 k s - c4 k * Qp k s) / (s : ℂ)) = Q2 k := rfl
  rw [e] at h
  refine h.congr_deriv ?_
  have e2 : (-(1 : ℂ) * Qp1 k t - c4 k * Qp k t) / (t : ℂ) = Q2 k t := rfl
  rw [e2]; simp only [Q3]; ring

lemma dQ3 (k t : ℝ) (ht : 0 < t) : HasDerivAt (Q3 k) (Q4 k t) t := by
  have h := step k t ht 2 (Q2 k) (Qp1 k) _ _ (dQ2 k t ht) (dQ1 k t ht)
  have e : (fun s : ℝ => (-(2 : ℂ) * Q2 k s - c4 k * Qp1 k s) / (s : ℂ)) = Q3 k := rfl
  rw [e] at h
  refine h.congr_deriv ?_
  have e2 : (-(2 : ℂ) * Q2 k t - c4 k * Qp1 k t) / (t : ℂ) = Q3 k t := rfl
  rw [e2]; simp only [Q4]; ring

/-- recursion bound at `t = r^2` -/
lemma rec_bound (r : ℝ) (hr : 1 ≤ r) (n : ℕ) (μ c : ℂ) (u v : ℂ) (A B : ℝ)
    (hu : r ^ (n + 1) * ‖u‖ ≤ A) (hv : r ^ n * ‖v‖ ≤ B) :
    r ^ (n + 2) * ‖(-μ * u - c * v) / ((r ^ 2 : ℝ) : ℂ)‖ ≤ ‖μ‖ * A + ‖c‖ * B := by
  have hr0 : 0 < r := by linarith
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hn : r ^ (n + 2) / r ^ 2 = r ^ n := by
    rw [pow_add]; field_simp
  have hnn : r ^ n ≤ r ^ (n + 1) := pow_le_pow_right₀ hr (by omega)
  have h1 : ‖-μ * u - c * v‖ ≤ ‖μ‖ * ‖u‖ + ‖c‖ * ‖v‖ := by
    calc ‖-μ * u - c * v‖ ≤ ‖-μ * u‖ + ‖c * v‖ := norm_sub_le _ _
      _ = ‖μ‖ * ‖u‖ + ‖c‖ * ‖v‖ := by rw [norm_mul, norm_mul, norm_neg]
  calc r ^ (n + 2) * (‖-μ * u - c * v‖ / r ^ 2)
      = r ^ n * ‖-μ * u - c * v‖ := by rw [← hn]; field_simp
    _ ≤ r ^ n * (‖μ‖ * ‖u‖ + ‖c‖ * ‖v‖) := by gcongr
    _ = ‖μ‖ * (r ^ n * ‖u‖) + ‖c‖ * (r ^ n * ‖v‖) := by ring
    _ ≤ ‖μ‖ * (r ^ (n + 1) * ‖u‖) + ‖c‖ * B := by
        gcongr
    _ ≤ ‖μ‖ * A + ‖c‖ * B := by gcongr

/-- profile bounds: `r^m ‖Q_m(r^2)‖ ≤ K r^{-1/2}` for `1 ≤ m ≤ 4` and `‖y‖ = r ≥ 1` -/
lemma profile_bounds (k : ℝ) (hk : 0 < k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y : R2, 1 ≤ ‖y‖ →
      ‖y‖ * ‖Qp1 k (‖y‖ ^ 2)‖ ≤ K * ‖y‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖y‖ ^ 2 * ‖Q2 k (‖y‖ ^ 2)‖ ≤ K * ‖y‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖y‖ ^ 3 * ‖Q3 k (‖y‖ ^ 2)‖ ≤ K * ‖y‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖y‖ ^ 4 * ‖Q4 k (‖y‖ ^ 2)‖ ≤ K * ‖y‖ ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C0, hC0⟩ := phi_decay k hk
  obtain ⟨C1, hC1⟩ := Qp1_bound k hk
  set c := ‖c4 k‖
  set A1 := |C1|
  set A0 := |C0|
  set A2 := 1 * A1 + c * A0
  set A3 := 2 * A2 + c * A1
  set A4 := 3 * A3 + c * A2
  have hc : 0 ≤ c := norm_nonneg _
  have hA1 : 0 ≤ A1 := abs_nonneg _
  have hA2 : 0 ≤ A2 := by positivity
  have hA3 : 0 ≤ A3 := by positivity
  refine ⟨A1 + A2 + A3 + A4, by positivity, fun y hy => ?_⟩
  set r := ‖y‖ with hrdef
  have hr0 : 0 < r := by linarith
  set ρ := r ^ (-(1 / 2 : ℝ))
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hr0 _
  have hy0 : y ≠ 0 := by
    intro h; have : r = 0 := by rw [hrdef, h, norm_zero]
    linarith
  have h0 : r ^ 0 * ‖Qp k (r ^ 2)‖ ≤ A0 * ρ := by
    have := (hC0 0 y (by simpa using hy)).1
    rw [phi_eq_Qp k hk y 0 hy0] at this
    simp only [sub_zero] at this
    rw [pow_zero, one_mul]
    exact this.trans (by gcongr; exact le_abs_self _)
  have h1 : r ^ (0 + 1) * ‖Qp1 k (r ^ 2)‖ ≤ A1 * ρ := by
    have := hC1 (r ^ 2) (by nlinarith)
    have e : (r ^ 2) ^ (-(3 / 4 : ℝ)) = ρ / r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
        show ((2 : ℕ) : ℝ) * -(3 / 4 : ℝ) = -(1 / 2) - 1 by norm_num, Real.rpow_sub_one hr0.ne']
    rw [e] at this
    rw [zero_add, pow_one]
    calc r * ‖Qp1 k (r ^ 2)‖ ≤ r * (C1 * (ρ / r)) := by gcongr
      _ = C1 * ρ := by field_simp
      _ ≤ A1 * ρ := by gcongr; exact le_abs_self _
  have e2 : ∀ t : ℝ, t = r ^ 2 → ((r ^ 2 : ℝ) : ℂ) = (t : ℂ) := fun t ht => by rw [ht]
  have h2 : r ^ (0 + 2) * ‖Q2 k (r ^ 2)‖ ≤ ‖(1 : ℂ)‖ * (A1 * ρ) + ‖c4 k‖ * (A0 * ρ) := by
    have := rec_bound r hy 0 1 (c4 k) _ _ _ _ h1 h0
    simpa [Q2] using this
  have h2' : r ^ (1 + 1) * ‖Q2 k (r ^ 2)‖ ≤ A2 * ρ := by
    simp only [norm_one, Nat.reduceAdd] at h2 ⊢; simp only [A2]; linarith
  have h3 : r ^ (1 + 2) * ‖Q3 k (r ^ 2)‖ ≤ ‖(2 : ℂ)‖ * (A2 * ρ) + ‖c4 k‖ * (A1 * ρ) := by
    have := rec_bound r hy 1 2 (c4 k) _ _ _ _ h2' (by simpa using h1)
    simpa [Q3] using this
  have h3' : r ^ (2 + 1) * ‖Q3 k (r ^ 2)‖ ≤ A3 * ρ := by
    rw [Complex.norm_two] at h3; simp only [Nat.reduceAdd] at h3 ⊢; simp only [A3]; linarith
  have h4 : r ^ (2 + 2) * ‖Q4 k (r ^ 2)‖ ≤ ‖(3 : ℂ)‖ * (A3 * ρ) + ‖c4 k‖ * (A2 * ρ) := by
    have := rec_bound r hy 2 3 (c4 k) _ _ _ _ h3' (by simpa using h2')
    simpa [Q4] using this
  have h4' : r ^ 4 * ‖Q4 k (r ^ 2)‖ ≤ A4 * ρ := by
    have n3 : ‖(3 : ℂ)‖ = 3 := by simpa using Complex.norm_natCast 3
    rw [n3] at h4; simp only [Nat.reduceAdd] at h4 ⊢; simp only [A4]; linarith
  have hA4 : 0 ≤ A4 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [zero_add, pow_one] at h1; nlinarith
  · simp only [Nat.reduceAdd] at h2'; nlinarith
  · simp only [Nat.reduceAdd] at h3'; nlinarith
  · nlinarith

end PDY


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PDY

def DR (p : R2 → ℝ) (y : R2) (vp : R2 → ℝ) : Prop :=
  ∃ L : R2 →L[ℝ] ℝ, HasFDerivAt p L y ∧ ∀ c, L c = vp c

def DC (f : R2 → ℂ) (y : R2) (v : R2 → ℂ) : Prop :=
  ∃ L : R2 →L[ℝ] ℂ, HasFDerivAt f L y ∧ ∀ c, L c = v c

lemma DR.const (a : ℝ) (y : R2) : DR (fun _ => a) y (fun _ => 0) :=
  ⟨0, hasFDerivAt_const a y, fun _ => rfl⟩

lemma DR.inner (v y : R2) : DR (fun x => inner ℝ v x) y (fun c => inner ℝ v c) :=
  ⟨innerSL ℝ v, (innerSL ℝ v).hasFDerivAt, fun c => by simp⟩

lemma DR.mul {p q : R2 → ℝ} {y : R2} {vp vq : R2 → ℝ} (hp : DR p y vp) (hq : DR q y vq) :
    DR (fun x => p x * q x) y (fun c => vp c * q y + p y * vq c) := by
  obtain ⟨L, hL, hLv⟩ := hp
  obtain ⟨M, hM, hMv⟩ := hq
  exact ⟨_, hL.mul hM, fun c => by simp [hLv, hMv]; ring⟩

lemma DR.add {p q : R2 → ℝ} {y : R2} {vp vq : R2 → ℝ} (hp : DR p y vp) (hq : DR q y vq) :
    DR (fun x => p x + q x) y (fun c => vp c + vq c) := by
  obtain ⟨L, hL, hLv⟩ := hp
  obtain ⟨M, hM, hMv⟩ := hq
  exact ⟨_, hL.add hM, fun c => by simp [hLv, hMv]⟩

lemma DC.add {f g : R2 → ℂ} {y : R2} {v w : R2 → ℂ} (hf : DC f y v) (hg : DC g y w) :
    DC (fun x => f x + g x) y (fun c => v c + w c) := by
  obtain ⟨L, hL, hLv⟩ := hf
  obtain ⟨M, hM, hMv⟩ := hg
  exact ⟨_, hL.add hM, fun c => by simp [hLv, hMv]⟩

lemma DC.congr {f : R2 → ℂ} {y : R2} {v w : R2 → ℂ} (h : DC f y v) (hw : ∀ c, v c = w c) :
    DC f y w := by
  obtain ⟨L, hL, hLv⟩ := h
  exact ⟨L, hL, fun c => (hLv c).trans (hw c)⟩

lemma DC.fderiv_eq {f : R2 → ℂ} {y : R2} {v : R2 → ℂ} (h : DC f y v) (c : R2) :
    fderiv ℝ f y c = v c := by
  obtain ⟨L, hL, hv⟩ := h
  rw [hL.fderiv, hv]

lemma DC.term {p : R2 → ℝ} {y : R2} {vp : R2 → ℝ} (hp : DR p y vp) {q : ℝ → ℂ} {q1 : ℂ}
    (hq : HasDerivAt q q1 (‖y‖ ^ 2)) :
    DC (fun x => (p x : ℂ) * q (‖x‖ ^ 2)) y
      (fun c => (vp c : ℂ) * q (‖y‖ ^ 2) + (p y : ℂ) * ((2 * inner ℝ c y : ℝ) : ℂ) * q1) := by
  obtain ⟨L, hL, hLv⟩ := hp
  have h1 : HasFDerivAt (fun x => (p x : ℂ)) (Complex.ofRealCLM.comp L) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hL
  have h2 : HasFDerivAt (fun x : R2 => q (‖x‖ ^ 2))
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) q1).comp (2 • innerSL ℝ y)) y :=
    hq.hasFDerivAt.comp y (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  refine ⟨_, h1.mul h2, fun c => ?_⟩
  simp [hLv, real_inner_comm, Complex.real_smul]
  ring

section
variable (k : ℝ) (e : R2)

noncomputable def L0 (y : R2) : ℂ := ((2 * inner ℝ e y : ℝ) : ℂ) * Qp1 k (‖y‖ ^ 2)
noncomputable def L1 (y b : R2) : ℂ := ((2 * inner ℝ e b : ℝ) : ℂ) * Qp1 k (‖y‖ ^ 2) +
  ((4 * inner ℝ e y * inner ℝ b y : ℝ) : ℂ) * Q2 k (‖y‖ ^ 2)
noncomputable def L2 (y a b : R2) : ℂ :=
  ((4 * inner ℝ e b * inner ℝ a y + 4 * inner ℝ e a * inner ℝ b y +
    4 * inner ℝ e y * inner ℝ b a : ℝ) : ℂ) * Q2 k (‖y‖ ^ 2) +
  ((8 * inner ℝ e y * inner ℝ b y * inner ℝ a y : ℝ) : ℂ) * Q3 k (‖y‖ ^ 2)
noncomputable def L3 (y c a b : R2) : ℂ :=
  ((4 * inner ℝ e b * inner ℝ a c + 4 * inner ℝ e a * inner ℝ b c +
    4 * inner ℝ e c * inner ℝ b a : ℝ) : ℂ) * Q2 k (‖y‖ ^ 2) +
  (((4 * inner ℝ e b * inner ℝ a y + 4 * inner ℝ e a * inner ℝ b y +
    4 * inner ℝ e y * inner ℝ b a) * (2 * inner ℝ c y) +
    8 * (inner ℝ e c * inner ℝ b y * inner ℝ a y + inner ℝ e y * inner ℝ b c * inner ℝ a y +
      inner ℝ e y * inner ℝ b y * inner ℝ a c) : ℝ) : ℂ) * Q3 k (‖y‖ ^ 2) +
  ((8 * inner ℝ e y * inner ℝ b y * inner ℝ a y * (2 * inner ℝ c y) : ℝ) : ℂ) * Q4 k (‖y‖ ^ 2)

variable {k e}

lemma DL0 {y : R2} (hy : y ≠ 0) : DC (L0 k e) y (L1 k e y) := by
  have hp : (0 : ℝ) < ‖y‖ ^ 2 := by positivity
  refine (DC.term (p := fun x => 2 * inner ℝ e x) ((DR.const 2 y).mul (DR.inner e y))
    (dQ1 k _ hp)).congr (fun c => ?_)
  simp only [L1]; push_cast; ring

lemma DL1 {y : R2} (hy : y ≠ 0) (b : R2) : DC (fun x => L1 k e x b) y (fun a => L2 k e y a b) := by
  have hp : (0 : ℝ) < ‖y‖ ^ 2 := by positivity
  refine (DC.add (DC.term (p := fun x => 2 * inner ℝ e b) (DR.const _ y) (dQ1 k _ hp))
    (DC.term (p := fun x => 4 * inner ℝ e x * inner ℝ b x)
      (((DR.const 4 y).mul (DR.inner e y)).mul (DR.inner b y)) (dQ2 k _ hp))).congr (fun c => ?_)
  simp only [L2]; push_cast; ring

lemma DL2 {y : R2} (hy : y ≠ 0) (a b : R2) :
    DC (fun x => L2 k e x a b) y (fun c => L3 k e y c a b) := by
  have hp : (0 : ℝ) < ‖y‖ ^ 2 := by positivity
  refine (DC.add (DC.term (p := fun x => 4 * inner ℝ e b * inner ℝ a x +
      4 * inner ℝ e a * inner ℝ b x + 4 * inner ℝ e x * inner ℝ b a)
      ((((DR.const _ y).mul (DR.inner a y)).add ((DR.const _ y).mul (DR.inner b y))).add
        (((DR.const 4 y).mul (DR.inner e y)).mul (DR.const _ y))) (dQ2 k _ hp))
    (DC.term (p := fun x => 8 * inner ℝ e x * inner ℝ b x * inner ℝ a x)
      ((((DR.const 8 y).mul (DR.inner e y)).mul (DR.inner b y)).mul (DR.inner a y))
      (dQ3 k _ hp))).congr (fun c => ?_)
  simp only [L3]; push_cast; ring

end

end PDY


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PDY

lemma inner_e (z : R2) : inner ℝ (pt 0 1 : R2) z = z 1 := by
  simp [pt, PiLp.inner_apply, Fin.sum_univ_two]

lemma norm_e : ‖(pt 0 1 : R2)‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [pt]

lemma coord_le (z : R2) (i : Fin 2) : |z i| ≤ ‖z‖ := by
  have := PiLp.norm_apply_le z i
  simpa [Real.norm_eq_abs] using this

lemma Qp_cd (k t : ℝ) (ht : 0 < t) : ContDiffAt ℝ 6 (Qp k) t := by
  have hJ : ContDiff ℝ 6 (Jt (k ^ 2 / 4)) := contDiff_PJ.comp (contDiff_const.mul contDiff_id)
  have hQs : ContDiff ℝ 6 (fun t => Qs (k ^ 2 / 4 * t)) :=
    contDiff_Qs.comp (contDiff_const.mul contDiff_id)
  have hell : ContDiffAt ℝ 6 ell t :=
    contDiffAt_const.mul (Real.contDiffAt_log.2 ht.ne')
  have hR : ContDiffAt ℝ 6 (Rt (k ^ 2 / 4)) t :=
    (hJ.contDiffAt.mul hell).add (contDiffAt_const.mul hQs.contDiffAt)
  have hc : ContDiff ℝ 6 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  exact (hc.contDiffAt.comp t hR).add
    (contDiffAt_const.mul (hc.contDiffAt.comp t hJ.contDiffAt))

lemma F_cd (k : ℝ) (hk : 0 < k) {y : R2} (hy : y ≠ 0) :
    ContDiffAt ℝ 6 (fun z => Phi k z 0) y := by
  have h : ContDiffAt ℝ 6 (fun x : R2 => Qp k (‖x‖ ^ 2)) y :=
    (Qp_cd k _ (pow_pos (norm_pos_iff.2 hy) 2)).comp y (contDiff_norm_sq ℝ).contDiffAt
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hy] with x hx
  rw [phi_eq_Qp k hk x 0 hx, sub_zero]

lemma app {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {A : R2 → (R2 →L[ℝ] E')}
    {z : R2} (hA : DifferentiableAt ℝ A z) (v w : R2) :
    fderiv ℝ (fun y => A y v) z w = fderiv ℝ A z w v := by
  rw [fderiv_clm_apply hA (differentiableAt_const v)]; simp

section
variable (k : ℝ) (hk : 0 < k)
include hk

lemma G_eq {y : R2} (hy : y ≠ 0) :
    fderiv ℝ (fun z => Phi k z 0) y (pt 0 1) = L0 k (pt 0 1) y := by
  have hpos : (0 : ℝ) < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.2 hy) 2
  have hev : (fun z => Phi k z 0) =ᶠ[𝓝 y] fun x => ((1 : ℝ) : ℂ) * Qp k (‖x‖ ^ 2) := by
    filter_upwards [eventually_ne_nhds hy] with x hx
    rw [phi_eq_Qp k hk x 0 hx, sub_zero]; simp
  rw [hev.fderiv_eq]
  refine ((DC.term (p := fun _ => (1 : ℝ)) (DR.const 1 y)
    (hasDerivAt_Qp k _ hpos.ne')).fderiv_eq _).trans ?_
  simp only [L0]; push_cast; ring

lemma G_cd {y : R2} (hy : y ≠ 0) :
    ContDiffAt ℝ 5 (fun y => fderiv ℝ (fun z => Phi k z 0) y (pt 0 1)) y :=
  ((F_cd k hk hy).fderiv_right (m := 5) (by norm_num)).clm_apply contDiffAt_const

lemma G_ev {y : R2} (hy : y ≠ 0) :
    (fun y => fderiv ℝ (fun z => Phi k z 0) y (pt 0 1)) =ᶠ[𝓝 y] L0 k (pt 0 1) := by
  filter_upwards [eventually_ne_nhds hy] with x hx
  exact G_eq k hk hx

lemma dG {y : R2} (hy : y ≠ 0) (b : R2) :
    fderiv ℝ (fun y => fderiv ℝ (fun z => Phi k z 0) y (pt 0 1)) y b = L1 k (pt 0 1) y b := by
  rw [(G_ev k hk hy).fderiv_eq, (DL0 hy).fderiv_eq]

lemma ddG {y : R2} (hy : y ≠ 0) (a b : R2) :
    fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ (fun z => Phi k z 0) y (pt 0 1))) y a b =
      L2 k (pt 0 1) y a b := by
  have hd := ((G_cd k hk hy).fderiv_right (m := 4) (by norm_num)).differentiableAt (by norm_num)
  rw [← app hd b a]
  have hev : (fun y' => fderiv ℝ (fun y => fderiv ℝ (fun z => Phi k z 0) y (pt 0 1)) y' b)
      =ᶠ[𝓝 y] fun y' => L1 k (pt 0 1) y' b := by
    filter_upwards [eventually_ne_nhds hy] with x hx
    exact dG k hk hx b
  rw [hev.fderiv_eq, (DL1 hy b).fderiv_eq]

lemma dddG {y : R2} (hy : y ≠ 0) (u a b : R2) :
    fderiv ℝ (fun y'' => fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ (fun z => Phi k z 0) y (pt 0 1)))
      y'' u) y a b = L3 k (pt 0 1) y a u b := by
  have hd := ((((G_cd k hk hy).fderiv_right (m := 4) (by norm_num)).fderiv_right (m := 3)
    (by norm_num)).clm_apply (contDiffAt_const (c := u))).differentiableAt (by norm_num)
  rw [← app hd b a]
  have hev : (fun y'' => fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ (fun z => Phi k z 0) y (pt 0 1)))
      y'' u b) =ᶠ[𝓝 y] fun y'' => L2 k (pt 0 1) y'' u b := by
    filter_upwards [eventually_ne_nhds hy] with x hx
    exact ddG k hk hx u b
  rw [hev.fderiv_eq, (DL2 hy u b).fderiv_eq]

end

lemma tb {p : ℝ} {q : ℂ} {P r B : ℝ} (m : ℕ) (hr : 0 < r) (hP : 0 ≤ P)
    (hp : |p| ≤ P * r ^ m) (hq : r ^ (m + 1) * ‖q‖ ≤ B) : ‖(p : ℂ) * q‖ ≤ P * (B / r) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |p| * ‖q‖ ≤ P * r ^ m * ‖q‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ = P * ((r ^ (m + 1) * ‖q‖) / r) := by rw [pow_succ]; field_simp
    _ ≤ P * (B / r) := by gcongr

lemma a2 {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

lemma Lbounds (k : ℝ) {e y a b c : R2} {M' B : ℝ} (hM : 0 ≤ M') (hy1 : 1 ≤ ‖y‖)
    (he : ‖e‖ ≤ 1) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (hey : |inner ℝ e y| ≤ M')
    (h1 : ‖y‖ * ‖Qp1 k (‖y‖ ^ 2)‖ ≤ B) (h2 : ‖y‖ ^ 2 * ‖Q2 k (‖y‖ ^ 2)‖ ≤ B)
    (h3 : ‖y‖ ^ 3 * ‖Q3 k (‖y‖ ^ 2)‖ ≤ B) (h4 : ‖y‖ ^ 4 * ‖Q4 k (‖y‖ ^ 2)‖ ≤ B) :
    ‖L0 k e y‖ ≤ (52 + 40 * M') * (B / ‖y‖) ∧ ‖L1 k e y b‖ ≤ (52 + 40 * M') * (B / ‖y‖) ∧
    ‖L2 k e y a b‖ ≤ (52 + 40 * M') * (B / ‖y‖) ∧
    ‖L3 k e y c a b‖ ≤ (52 + 40 * M') * (B / ‖y‖) := by
  set r := ‖y‖ with hr
  have hr0 : 0 < r := by linarith
  have hB : 0 ≤ B := le_trans (by positivity) h1
  have hBr : 0 ≤ B / r := by positivity
  have h1' : r ^ (0 + 1) * ‖Qp1 k (r ^ 2)‖ ≤ B := by simpa using h1
  have iv : ∀ v w : R2, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |inner ℝ v w| ≤ 1 := fun v w hv hw =>
    (abs_real_inner_le_norm v w).trans (by nlinarith [norm_nonneg v, norm_nonneg w])
  have iy : ∀ v : R2, ‖v‖ ≤ 1 → |inner ℝ v y| ≤ r := fun v hv =>
    (abs_real_inner_le_norm v y).trans (by nlinarith [norm_nonneg v, norm_nonneg y])
  have n2 : |(2 : ℝ)| ≤ 2 := by norm_num
  have n4 : |(4 : ℝ)| ≤ 4 := by norm_num
  have n8 : |(8 : ℝ)| ≤ 8 := by norm_num
  -- p2-type polynomial bound
  have P2 : ∀ a b : R2, ‖a‖ ≤ 1 → ‖b‖ ≤ 1 →
      |4 * inner ℝ e b * inner ℝ a y + 4 * inner ℝ e a * inner ℝ b y +
        4 * inner ℝ e y * inner ℝ b a| ≤ (8 + 4 * M') * r := by
    intro a b ha hb
    have t1 := a2 (a2 n4 (iv e b he hb)) (iy a ha)
    have t2 := a2 (a2 n4 (iv e a he ha)) (iy b hb)
    have t3 := a2 (a2 n4 hey) (iv b a hb ha)
    have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold L0
    refine (tb (P := 2 * M') 0 hr0 (by positivity) ?_ h1').trans ?_
    · simpa using a2 n2 hey
    · nlinarith
  · unfold L1
    refine (norm_add_le _ _).trans ((add_le_add (tb (P := 2) 0 hr0 (by norm_num) ?_ h1')
      (tb (P := 4 * M') 1 hr0 (by positivity) ?_ h2)).trans ?_)
    · simpa using a2 n2 (iv e b he hb)
    · simpa using a2 (a2 n4 hey) (iy b hb)
    · nlinarith
  · unfold L2
    refine (norm_add_le _ _).trans ((add_le_add (tb (P := 8 + 4 * M') 1 hr0 (by positivity)
      (by simpa using P2 a b ha hb) h2)
      (tb (P := 8 * M') 2 hr0 (by positivity) ?_ h3)).trans ?_)
    · have := a2 (a2 (a2 n8 hey) (iy b hb)) (iy a ha)
      nlinarith
    · nlinarith
  · unfold L3
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (tb (P := 12) 1 hr0 (by norm_num) ?_ h2)
      (tb (P := 24 + 24 * M') 2 hr0 (by positivity) ?_ h3))
      (tb (P := 16 * M') 3 hr0 (by positivity) ?_ h4)).trans ?_
    · have t1 := a2 (a2 n4 (iv e b he hb)) (iv a c ha hc)
      have t2 := a2 (a2 n4 (iv e a he ha)) (iv b c hb hc)
      have t3 := a2 (a2 n4 (iv e c he hc)) (iv b a hb ha)
      have := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add t1 t2)) t3)
      nlinarith
    · have s1 := a2 (P2 a b ha hb) (a2 n2 (iy c hc))
      have u1 := a2 (a2 (iv e c he hc) (iy b hb)) (iy a ha)
      have u2 := a2 (a2 hey (iv b c hb hc)) (iy a ha)
      have u3 := a2 (a2 hey (iy b hb)) (iv a c ha hc)
      have s2 := a2 n8 ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add u1 u2)) u3))
      have := (abs_add_le _ _).trans (add_le_add s1 s2)
      have hrr : M' * r ≤ M' * r ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hM
      nlinarith
    · have := a2 (a2 (a2 (a2 n8 hey) (iy b hb)) (iy a ha)) (a2 n2 (iy c hc))
      nlinarith
    · nlinarith

end PDY


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PFF
open PDY

noncomputable def f (k r : ℝ) : ℂ := 2 * Qp k (r ^ 2)
noncomputable def f1 (k r : ℝ) : ℂ := 4 * (r : ℂ) * Qp1 k (r ^ 2)
noncomputable def E (k r : ℝ) : ℂ := Complex.exp (-(Complex.I * k * r))
noncomputable def w (k r : ℝ) : ℂ := E k r * ((Real.sqrt r : ℝ) : ℂ) * f k r
noncomputable def w1 (k r : ℝ) : ℂ :=
  E k r * ((Real.sqrt r : ℝ) : ℂ) * (f1 k r + (1 / (2 * (r : ℂ)) - Complex.I * k) * f k r)
noncomputable def w2 (k r : ℝ) : ℂ := -2 * Complex.I * k * w1 k r - w k r / (4 * (r : ℂ) ^ 2)

lemma hf (k r : ℝ) (hr : 0 < r) : HasDerivAt (f k) (f1 k r) r := by
  have h := ((hasDerivAt_Qp k (r ^ 2) (by positivity)).scomp r (hasDerivAt_pow 2 r)).const_mul 2
  refine h.congr_deriv ?_
  simp only [f1, Complex.real_smul]; push_cast; ring

lemma hf1 (k r : ℝ) (hr : 0 < r) :
    HasDerivAt (f1 k) (-(f1 k r) / r - (k : ℂ) ^ 2 * f k r) r := by
  have h := ((hasDerivAt_ofReal_id r).const_mul 4).mul
    ((dQ1 k (r ^ 2) (by positivity)).scomp r (hasDerivAt_pow 2 r))
  refine h.congr_deriv ?_
  have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simp only [f1, f, Q2, c4, Complex.real_smul, Function.comp_apply]; push_cast
  field_simp; ring

lemma hE (k r : ℝ) : HasDerivAt (E k) (E k r * (-(Complex.I * k))) r := by
  have he : HasDerivAt (fun s : ℝ => -(Complex.I * k * s)) (-(Complex.I * k)) r := by
    have := ((hasDerivAt_ofReal_id r).const_mul (Complex.I * k)).neg
    exact this.congr_deriv (by ring)
  exact he.cexp

lemma hS (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => ((Real.sqrt s : ℝ) : ℂ)) (((1 / (2 * Real.sqrt r)) : ℝ) : ℂ) r :=
  (Real.hasDerivAt_sqrt hr.ne').ofReal_comp

lemma hw (k r : ℝ) (hr : 0 < r) : HasDerivAt (w k) (w1 k r) r := by
  have h := ((hE k r).mul (hS r hr)).mul (hf k r hr)
  refine h.congr_deriv ?_
  have hs : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.2 hr
  have hsc : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hrr : (r : ℂ) = ((Real.sqrt r : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  simp only [w1, Pi.mul_apply]; push_cast
  rw [hrr]; field_simp; ring

lemma hw1 (k r : ℝ) (hr : 0 < r) : HasDerivAt (w1 k) (w2 k r) r := by
  have hP : HasDerivAt (fun s : ℝ => f1 k s + (1 / (2 * (s : ℂ)) - Complex.I * k) * f k s)
      ((-(f1 k r) / r - (k : ℂ) ^ 2 * f k r) + ((-(1 / (2 * (r : ℂ) ^ 2))) * f k r +
        (1 / (2 * (r : ℂ)) - Complex.I * k) * f1 k r)) r := by
    have hinv : HasDerivAt (fun s : ℝ => 1 / (2 * (s : ℂ)) - Complex.I * k)
        (-(1 / (2 * (r : ℂ) ^ 2))) r := by
      have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have h0 := (((hasDerivAt_ofReal_id r).const_mul 2).inv (by simpa using this)).sub_const
        (Complex.I * k)
      refine (h0.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp)
      field_simp
    exact (hf1 k r hr).add (hinv.mul (hf k r hr))
  have h := ((hE k r).mul (hS r hr)).mul hP
  refine h.congr_deriv ?_
  have hs : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.2 hr
  have hsc : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hrr : (r : ℂ) = ((Real.sqrt r : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  simp only [w2, w1, w, Pi.mul_apply]; push_cast
  rw [hrr]; field_simp; ring_nf; simp only [Complex.I_sq]; ring

end PFF


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PFF
open PDY

noncomputable def cL (k : ℝ) : ℂ := Complex.I / (2 * (Real.sqrt k : ℂ)) *
  (Real.sqrt (2 / Real.pi) : ℂ) * Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I)

noncomputable def Dh (x : ℝ) : ℂ := (Real.sqrt x : ℂ) * hankel01 x -
  (Real.sqrt (2 / Real.pi) : ℂ) * Complex.exp ((x - Real.pi / 4 : ℝ) * Complex.I)

lemma norm_pt0 (r : ℝ) (hr : 0 < r) : ‖(pt r 0 : R2)‖ = r := by
  rw [EuclideanSpace.norm_eq]; simp [pt, Real.sqrt_sq_eq_abs, abs_of_pos hr]

lemma f_eq (k : ℝ) (hk : 0 < k) (r : ℝ) (hr : 0 < r) :
    f k r = Complex.I / 2 * hankel01 (k * r) := by
  have hne : (pt r 0 : R2) ≠ 0 := by
    intro h; have := norm_pt0 r hr; rw [h, norm_zero] at this; linarith
  have h1 := phi_eq_Qp k hk (pt r 0) 0 hne
  rw [sub_zero, norm_pt0 r hr] at h1
  simp only [f]; rw [← h1]
  simp only [Phi, hk.ne', if_false, sub_zero, norm_pt0 r hr]; ring

lemma hank_lim : Tendsto Dh atTop (𝓝 0) := by
  have hJ := (Complex.continuous_ofReal.tendsto 0).comp besselJ0_asymptotics.1
  have hY := (Complex.continuous_ofReal.tendsto 0).comp besselY0_asymptotics.1
  have := hJ.add (hY.const_mul Complex.I)
  simp only [Complex.ofReal_zero, mul_zero, add_zero] at this
  refine this.congr (fun x => ?_)
  simp only [Function.comp, hankel01, Dh]
  rw [Complex.exp_mul_I]; push_cast; ring

lemma hk_tend (k : ℝ) (hk : 0 < k) : Tendsto (fun r : ℝ => k * r) atTop atTop :=
  tendsto_id.const_mul_atTop hk

lemma w_sub (k : ℝ) (hk : 0 < k) (r : ℝ) (hr : 0 < r) :
    w k r - cL k = Complex.I / (2 * (Real.sqrt k : ℂ)) * E k r * Dh (k * r) := by
  have hsk : (Real.sqrt k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hk).ne'
  have hE2 : E k r * Complex.exp ((k * r - Real.pi / 4 : ℝ) * Complex.I) =
      Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) := by
    rw [E, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [w, cL, Dh]
  rw [f_eq k hk r hr, Real.sqrt_mul hk.le, ← hE2]
  push_cast
  field_simp

lemma lim_w (k : ℝ) (hk : 0 < k) : Tendsto (w k) atTop (𝓝 (cL k)) := by
  have hD := hank_lim.comp (hk_tend k hk)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  rw [tendsto_sub_nhds_zero_iff.symm]
  refine squeeze_zero_norm' ?_ ((hD.norm.const_mul (1 / (2 * Real.sqrt k))).trans_eq (by simp))
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [w_sub k hk r hr]
  have hE : ‖E k r‖ = 1 := by
    rw [E, Complex.norm_exp]; simp
  rw [norm_mul, norm_mul, hE, norm_div, Complex.norm_I, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hsk.le]
  simp only [Function.comp, RCLike.norm_ofNat]
  apply le_of_eq; ring

noncomputable def Oh (x : ℝ) : ℂ := (Real.sqrt x : ℂ) * (deriv hankel01 x - Complex.I * hankel01 x)

lemma f1_eq (k : ℝ) (hk : 0 < k) (r : ℝ) (hr : 0 < r) :
    f1 k r = Complex.I / 2 * k * deriv hankel01 (k * r) := by
  have hx : 0 < k * r := mul_pos hk hr
  have hev : (fun y => -2 * Complex.I * f k (y / k)) =ᶠ[𝓝 (k * r)] hankel01 := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [f_eq k hk (y / k) (div_pos hy hk), mul_div_cancel₀ _ hk.ne']
    ring_nf; rw [Complex.I_sq]; ring
  have hd := (((hf k (k * r / k) (div_pos hx hk)).scomp (k * r)
    ((hasDerivAt_id (k * r)).div_const k)).const_mul (-2 * Complex.I))
  have := (hd.congr_of_eventuallyEq hev.symm).deriv
  rw [this, mul_div_cancel_left₀ _ hk.ne']
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Complex.real_smul, id]; push_cast
  field_simp; ring_nf; rw [Complex.I_sq]; ring

lemma w1_eq (k : ℝ) (hk : 0 < k) (r : ℝ) (hr : 0 < r) :
    w1 k r = Complex.I / 2 * (Real.sqrt k : ℂ) * E k r * Oh (k * r) +
      Complex.I / (4 * (Real.sqrt k : ℂ) * r) * E k r *
        ((Real.sqrt (k * r) : ℂ) * hankel01 (k * r)) := by
  have hsk : (Real.sqrt k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hk).ne'
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hkk : (k : ℂ) = (Real.sqrt k : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hk.le]
  simp only [w1, Oh]
  rw [f1_eq k hk r hr, f_eq k hk r hr, Real.sqrt_mul hk.le]
  push_cast
  rw [hkk]
  field_simp
  ring_nf

lemma lim_w1 (k : ℝ) (hk : 0 < k) : Tendsto (w1 k) atTop (𝓝 0) := by
  have hO := hankel01_outgoing.comp (hk_tend k hk)
  have hD := hank_lim.comp (hk_tend k hk)
  have hsk : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
  set B := 1 + Real.sqrt (2 / Real.pi)
  have hbd : ∀ᶠ r in atTop, ‖(Real.sqrt (k * r) : ℂ) * hankel01 (k * r)‖ ≤ B := by
    filter_upwards [(hD.norm.eventually (gt_mem_nhds (by norm_num : ‖(0:ℂ)‖ < 1)))] with r hr
    have e : (Real.sqrt (k * r) : ℂ) * hankel01 (k * r) = Dh (k * r) +
        (Real.sqrt (2 / Real.pi) : ℂ) * Complex.exp ((k * r - Real.pi / 4 : ℝ) * Complex.I) := by
      simp only [Dh]; ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_one]
    simp only [Function.comp] at hr
    simp only [B]; linarith
  have hlim : Tendsto (fun r : ℝ => Real.sqrt k / 2 * ‖Oh (k * r)‖ +
      B / (4 * Real.sqrt k) * r⁻¹) atTop (𝓝 0) := by
    have h1 := hO.norm.const_mul (Real.sqrt k / 2)
    have h2 := tendsto_inv_atTop_zero.const_mul (B / (4 * Real.sqrt k))
    simpa [Function.comp, Oh] using h1.add h2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hbd, eventually_gt_atTop 0] with r hb hr
  have hE : ‖E k r‖ = 1 := by rw [E, Complex.norm_exp]; simp
  rw [w1_eq k hk r hr]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_mul, norm_mul, norm_mul, hE, norm_div, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hsk.le]; simp; left; ring
  · rw [norm_mul, norm_mul, hE, norm_div, Complex.norm_I]
    have : ‖(4 * (Real.sqrt k : ℂ) * r)‖ = 4 * Real.sqrt k * r := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hsk.le,
        Real.norm_of_nonneg hr.le]; simp
    rw [this, mul_one, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    calc ‖(Real.sqrt (k * r) : ℂ) * hankel01 (k * r)‖ ≤ B := hb
      _ = B / (4 * Real.sqrt k) * r⁻¹ * (4 * Real.sqrt k * r) := by field_simp

end PFF


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PFF
open PDY

lemma tail (Z Z' : ℝ → ℂ) (r0 C : ℝ) (m : ℕ) (hr0 : 0 < r0) (hZ : Tendsto Z atTop (𝓝 0))
    (hd : ∀ s, r0 ≤ s → HasDerivAt Z (Z' s) s)
    (hb : ∀ s, r0 ≤ s → ‖Z' s‖ ≤ C / s ^ (m + 2)) :
    ∀ r, r0 ≤ r → ‖Z r‖ ≤ C / ((m + 1 : ℝ) * r ^ (m + 1)) := by
  intro r hr
  have hrpos : 0 < r := hr0.trans_le hr
  have hC : 0 ≤ C := by
    have h := (norm_nonneg _).trans (hb r0 le_rfl)
    have hp : 0 < r0 ^ (m + 2) := pow_pos hr0 _
    by_contra hneg; push Not at hneg
    have : C / r0 ^ (m + 2) < 0 := div_neg_of_neg_of_pos hneg hp
    linarith
  have key : ∀ R, r ≤ R → ‖Z R - Z r‖ ≤ C / ((m + 1 : ℝ) * r ^ (m + 1)) -
      C / ((m + 1 : ℝ) * R ^ (m + 1)) := by
    intro R hR
    have hBd : ∀ s, 0 < s → HasDerivAt (fun s => C / ((m + 1 : ℝ) * r ^ (m + 1)) -
        C / ((m + 1 : ℝ) * s ^ (m + 1))) (C / s ^ (m + 2)) s := by
      intro s hs
      have h0 := (((hasDerivAt_pow (m + 1) s).const_mul ((m + 1 : ℝ))).inv
        (by positivity)).const_mul C
      have h1 := h0.const_sub (C / ((m + 1 : ℝ) * r ^ (m + 1)))
      refine (h1.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => by
        simp [div_eq_mul_inv])
      push_cast
      field_simp
      ring
    have := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (f := fun s => Z s - Z r)
      (a := r) (b := R) (f' := Z')
      (B := fun s => C / ((m + 1 : ℝ) * r ^ (m + 1)) - C / ((m + 1 : ℝ) * s ^ (m + 1)))
      (B' := fun s => C / s ^ (m + 2))
      (fun x hx => ((hd x (hr.trans hx.1)).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun x hx => ((hd x (hr.trans hx.1)).sub_const (Z r)).hasDerivWithinAt)
      (by simp)
      (fun x hx => (hBd x (hrpos.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (hBd x (hrpos.trans_le hx.1)).hasDerivWithinAt)
      (fun x hx => hb x (hr.trans hx.1)) (Set.right_mem_Icc.2 hR)
    simpa using this
  have ht : Tendsto (fun R => ‖Z R‖ + C / ((m + 1 : ℝ) * r ^ (m + 1))) atTop
      (𝓝 (0 + C / ((m + 1 : ℝ) * r ^ (m + 1)))) := by
    simpa using hZ.norm.add_const (C / ((m + 1 : ℝ) * r ^ (m + 1)))
  rw [zero_add] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop r] with R hR
  have h1 := key R hR
  have h2 : 0 ≤ C / ((m + 1 : ℝ) * R ^ (m + 1)) := by
    have : 0 < R := hrpos.trans_le hR
    positivity
  calc ‖Z r‖ = ‖Z R - (Z R - Z r)‖ := by ring_nf
    _ ≤ ‖Z R‖ + ‖Z R - Z r‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

noncomputable def E2 (k r : ℝ) : ℂ := Complex.exp (2 * Complex.I * k * r)
noncomputable def Zb (k r : ℝ) : ℂ := E2 k r * (w1 k r + w k r / (8 * Complex.I * k * (r : ℂ) ^ 2))
noncomputable def Zb' (k r : ℝ) : ℂ :=
  E2 k r * (w1 k r / (8 * Complex.I * k * (r : ℂ) ^ 2) - w k r / (4 * Complex.I * k * (r : ℂ) ^ 3))

lemma nE2 (k r : ℝ) : ‖E2 k r‖ = 1 := by
  rw [E2, Complex.norm_exp]; simp

lemma nden (k r : ℝ) (hk : 0 < k) (hr : 0 < r) (a : ℝ) (ha : 0 < a) (n : ℕ) :
    ‖((a : ℂ) * Complex.I * k * (r : ℂ) ^ n)‖ = a * k * r ^ n := by
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hk.le,
    Real.norm_of_nonneg hr.le, mul_one]

lemma hZb (k r : ℝ) (hk : 0 < k) (hr : 0 < r) : HasDerivAt (Zb k) (Zb' k r) r := by
  have hE2 : HasDerivAt (E2 k) (E2 k r * (2 * Complex.I * k)) r := by
    have := ((hasDerivAt_ofReal_id r).const_mul (2 * Complex.I * k)).cexp
    exact this.congr_deriv (by simp only [E2]; ring)
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hq : HasDerivAt (fun s : ℝ => w k s / (8 * Complex.I * k * (s : ℂ) ^ 2))
      ((w1 k r * (8 * Complex.I * k * (r : ℂ) ^ 2) - w k r * (8 * Complex.I * k * (2 * (r : ℂ)))) /
        (8 * Complex.I * k * (r : ℂ) ^ 2) ^ 2) r := by
    have hd : HasDerivAt (fun s : ℝ => 8 * Complex.I * k * (s : ℂ) ^ 2)
        (8 * Complex.I * k * (2 * (r : ℂ))) r := by
      have := ((hasDerivAt_ofReal_id r).pow 2).const_mul (8 * Complex.I * k)
      exact this.congr_deriv (by ring)
    exact (hw k r hr).div hd (by simp [hrc, hkc, Complex.I_ne_zero])
  have h := hE2.mul ((hw1 k r hr).add hq)
  refine h.congr_deriv ?_
  simp only [Zb', w2, Pi.add_apply]
  field_simp
  ring_nf

lemma lim_Zb (k : ℝ) (hk : 0 < k) : Tendsto (Zb k) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r => w k r / (8 * Complex.I * k * (r : ℂ) ^ 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun r : ℝ => ((r : ℂ) ^ 2)⁻¹) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop (α := ℝ) (n := 2) (by norm_num)).comp tendsto_id
      have h2 := (tendsto_inv_atTop_zero.comp this)
      have h3 := (Complex.continuous_ofReal.tendsto 0).comp h2
      refine h3.congr (fun r => ?_)
      simp
    have := (lim_w k hk).mul (hinv.const_mul (8 * Complex.I * k)⁻¹)
    simp only [mul_zero] at this
    refine this.congr (fun r => ?_)
    rw [div_eq_mul_inv, mul_inv]; ring
  have := (lim_w1 k hk).add h1
  rw [add_zero] at this
  have h0 : Tendsto (fun r => ‖w1 k r + w k r / (8 * Complex.I * k * (r : ℂ) ^ 2)‖) atTop
      (𝓝 0) := by simpa using this.norm
  refine squeeze_zero_norm (fun r => le_of_eq ?_) h0
  rw [Zb, norm_mul, nE2, one_mul]

lemma nZb' (k s : ℝ) (hk : 0 < k) (hs : 1 ≤ s) (a b : ℝ) (ha : ‖w1 k s‖ ≤ a)
    (hb : ‖w k s‖ ≤ b) : ‖Zb' k s‖ ≤ a / (8 * k) / s ^ 2 + b / (4 * k) / s ^ 3 := by
  have hs0 : 0 < s := by linarith
  rw [Zb', norm_mul, nE2, one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num, nden k s hk hs0 8 (by norm_num) 2,
      div_div]
    gcongr
  · rw [norm_div, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, nden k s hk hs0 4 (by norm_num) 3,
      div_div]
    gcongr

lemma w1_le (k s : ℝ) (hk : 0 < k) (hs : 0 < s) :
    ‖w1 k s‖ ≤ ‖Zb k s‖ + ‖w k s‖ / (8 * k) / s ^ 2 := by
  have e : w1 k s = (w1 k s + w k s / (8 * Complex.I * k * (s : ℂ) ^ 2)) -
      w k s / (8 * Complex.I * k * (s : ℂ) ^ 2) := by ring
  rw [e]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [Zb, norm_mul, nE2, one_mul, norm_div, show (8 : ℂ) = ((8 : ℝ) : ℂ) by norm_num,
    nden k s hk hs 8 (by norm_num) 2, div_div]

lemma wbounds (k : ℝ) (hk : 0 < k) : ∃ r0 K : ℝ, 1 ≤ r0 ∧ 0 ≤ K ∧ ∀ r, r0 ≤ r →
    ‖w k r‖ ≤ K ∧ ‖w1 k r‖ ≤ K / r ^ 2 ∧ ‖w k r - cL k‖ ≤ K / r := by
  set B0 := ‖cL k‖ + 1
  have ev : ∀ᶠ r in atTop, ‖w k r‖ ≤ B0 ∧ ‖w1 k r‖ ≤ 1 := by
    have h1 := (lim_w k hk).norm.eventually (gt_mem_nhds (show ‖cL k‖ < B0 by simp [B0]))
    have h2 := (lim_w1 k hk).norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp))
    filter_upwards [h1, h2] with r a b using ⟨a.le, b.le⟩
  obtain ⟨a, ha⟩ := eventually_atTop.1 ev
  set r0 := max a 1
  have hr0 : 1 ≤ r0 := le_max_right _ _
  have hB : ∀ s, r0 ≤ s → ‖w k s‖ ≤ B0 ∧ ‖w1 k s‖ ≤ 1 := fun s hs =>
    ha s ((le_max_left _ _).trans hs)
  have hB0 : 0 ≤ B0 := by positivity
  have hdZ : ∀ s, r0 ≤ s → HasDerivAt (Zb k) (Zb' k s) s := fun s hs =>
    hZb k s hk (by linarith)
  -- stage 1
  set C1 := 1 / (8 * k) + B0 / (4 * k)
  have st1 := tail (Zb k) (Zb' k) r0 C1 0 (by linarith) (lim_Zb k hk) hdZ (fun s hs => by
    have h := nZb' k s hk (hr0.trans hs) 1 B0 (hB s hs).2 (hB s hs).1
    have hs1 : 1 ≤ s := hr0.trans hs
    have : B0 / (4 * k) / s ^ 3 ≤ B0 / (4 * k) / s ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hs1 (by norm_num))
    calc ‖Zb' k s‖ ≤ _ := h
      _ ≤ 1 / (8 * k) / s ^ 2 + B0 / (4 * k) / s ^ 2 := by linarith
      _ = C1 / s ^ (0 + 2) := by simp only [C1]; ring)
  set K1 := C1 + B0 / (8 * k)
  have hw1a : ∀ s, r0 ≤ s → ‖w1 k s‖ ≤ K1 / s := by
    intro s hs
    have hs1 : 1 ≤ s := hr0.trans hs
    have hs0 : 0 < s := by linarith
    have h1 := w1_le k s hk hs0
    have h2 := st1 s hs
    have h3 : ‖w k s‖ / (8 * k) / s ^ 2 ≤ B0 / (8 * k) / s := by
      rw [div_le_div_iff₀ (by positivity) hs0]
      have : ‖w k s‖ / (8 * k) ≤ B0 / (8 * k) := by gcongr; exact (hB s hs).1
      nlinarith [mul_le_mul_of_nonneg_right this hs0.le, mul_le_mul_of_nonneg_left
        (show s ≤ s ^ 2 by nlinarith) (div_nonneg hB0 (by positivity : (0 : ℝ) ≤ 8 * k))]
    simp only [Nat.cast_zero, zero_add, one_mul, pow_one] at h2
    calc ‖w1 k s‖ ≤ _ := h1
      _ ≤ C1 / s + B0 / (8 * k) / s := by linarith
      _ = K1 / s := by simp only [K1]; ring
  -- stage 2
  set C2 := K1 / (8 * k) + B0 / (4 * k)
  have st2 := tail (Zb k) (Zb' k) r0 C2 1 (by linarith) (lim_Zb k hk) hdZ (fun s hs => by
    have hs1 : 1 ≤ s := hr0.trans hs
    have hs0 : 0 < s := by linarith
    have h := nZb' k s hk hs1 (K1 / s) B0 (hw1a s hs) (hB s hs).1
    calc ‖Zb' k s‖ ≤ _ := h
      _ = C2 / s ^ (1 + 2) := by simp only [C2]; field_simp; ring)
  set K2 := C2 / 2 + B0 / (8 * k)
  have hw1b : ∀ s, r0 ≤ s → ‖w1 k s‖ ≤ K2 / s ^ 2 := by
    intro s hs
    have hs0 : 0 < s := by linarith [hr0.trans hs]
    have h1 := w1_le k s hk hs0
    have h2 := st2 s hs
    have h3 : ‖w k s‖ / (8 * k) / s ^ 2 ≤ B0 / (8 * k) / s ^ 2 := by
      gcongr; exact (hB s hs).1
    have e : C2 / ((1 + 1 : ℝ) * s ^ (1 + 1)) = C2 / 2 / s ^ 2 := by ring
    rw [show ((1 : ℕ) : ℝ) = 1 by norm_num, e] at h2
    calc ‖w1 k s‖ ≤ _ := h1
      _ ≤ C2 / 2 / s ^ 2 + B0 / (8 * k) / s ^ 2 := by linarith
      _ = K2 / s ^ 2 := by simp only [K2]; ring
  -- stage 3
  have st3 := tail (fun r => w k r - cL k) (w1 k) r0 K2 0 (by linarith)
    (by simpa using (lim_w k hk).sub_const (cL k))
    (fun s hs => (hw k s (by linarith [hr0.trans hs])).sub_const _) (fun s hs => by
      simpa using hw1b s hs)
  have hK2 : 0 ≤ K2 := by
    have := (norm_nonneg _).trans (hw1b r0 le_rfl)
    have hp : 0 < r0 ^ 2 := by positivity
    by_contra hneg; push Not at hneg
    linarith [div_neg_of_neg_of_pos hneg hp]
  refine ⟨r0, B0 + K2, hr0, by positivity, fun r hr => ⟨?_, ?_, ?_⟩⟩
  · linarith [(hB r hr).1]
  · have hr2 : 0 < r ^ 2 := by have := hr0.trans hr; positivity
    calc ‖w1 k r‖ ≤ K2 / r ^ 2 := hw1b r hr
      _ ≤ (B0 + K2) / r ^ 2 := by gcongr; linarith
  · have hrp : 0 < r := by linarith [hr0.trans hr]
    have := st3 r hr
    simp only [Nat.cast_zero, zero_add, one_mul, pow_one] at this
    calc ‖w k r - cL k‖ ≤ K2 / r := this
      _ ≤ (B0 + K2) / r := by gcongr; linarith

end PFF


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PFF
open PDY

lemma hip (n : ℕ) (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => ((s : ℂ) ^ (n + 1))⁻¹) (-((n : ℂ) + 1) * ((r : ℂ) ^ (n + 2))⁻¹) r := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have h := ((hasDerivAt_ofReal_id r).pow (n + 1)).inv (pow_ne_zero _ hrc)
  refine h.congr_deriv ?_
  simp only [Pi.pow_apply, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

noncomputable def m1 (k s : ℝ) : ℂ := Complex.I * k - 1 / 2 * ((s : ℂ) ^ (0 + 1))⁻¹
noncomputable def ph (k s : ℝ) : ℂ := Complex.exp (Complex.I * k * s) * (((Real.sqrt s : ℝ) : ℂ))⁻¹
noncomputable def w3 (k s : ℝ) : ℂ := -2 * Complex.I * k * w2 k s -
  1 / 4 * ((s : ℂ) ^ (1 + 1))⁻¹ * w1 k s + 1 / 2 * ((s : ℂ) ^ (2 + 1))⁻¹ * w k s
noncomputable def u (k s : ℝ) : ℂ := w k s - cL k
noncomputable def X1 (k s : ℝ) : ℂ := m1 k s * u k s + w1 k s
noncomputable def Y1 (k s : ℝ) : ℂ := 1 / 2 * ((s : ℂ) ^ (1 + 1))⁻¹ * u k s + m1 k s * w1 k s + w2 k s
noncomputable def Y2 (k s : ℝ) : ℂ := -((s : ℂ) ^ (2 + 1))⁻¹ * u k s + ((s : ℂ) ^ (1 + 1))⁻¹ * w1 k s +
  m1 k s * w2 k s + w3 k s
noncomputable def X2 (k s : ℝ) : ℂ := m1 k s * X1 k s + Y1 k s
noncomputable def X2d (k s : ℝ) : ℂ := 1 / 2 * ((s : ℂ) ^ (1 + 1))⁻¹ * X1 k s + m1 k s * Y1 k s + Y2 k s
noncomputable def X3 (k s : ℝ) : ℂ := m1 k s * X2 k s + X2d k s

lemma hm1 (k r : ℝ) (hr : r ≠ 0) : HasDerivAt (m1 k) (1 / 2 * ((r : ℂ) ^ (1 + 1))⁻¹) r := by
  have h := ((hip 0 r hr).const_mul (1 / 2 : ℂ)).const_sub (Complex.I * k)
  refine h.congr_deriv ?_
  push_cast; ring

lemma hw2 (k r : ℝ) (hr : 0 < r) : HasDerivAt (w2 k) (w3 k r) r := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := ((hw1 k r hr).const_mul (-2 * Complex.I * k)).sub
    (((hip 1 r hr.ne').const_mul (1 / 4 : ℂ)).mul (hw k r hr))
  have e : w2 k = fun s => -2 * Complex.I * k * w1 k s - 1 / 4 * ((s : ℂ) ^ (1 + 1))⁻¹ * w k s := by
    funext s; simp only [w2]; ring
  rw [e]
  refine h.congr_deriv ?_
  simp only [w3]; push_cast; ring

lemma hu (k r : ℝ) (hr : 0 < r) : HasDerivAt (u k) (w1 k r) r := (hw k r hr).sub_const _

lemma hX1 (k r : ℝ) (hr : 0 < r) : HasDerivAt (X1 k) (Y1 k r) r := by
  have h := ((hm1 k r hr.ne').mul (hu k r hr)).add (hw1 k r hr)
  refine h.congr_deriv ?_
  simp only [Y1]

lemma hY1 (k r : ℝ) (hr : 0 < r) : HasDerivAt (Y1 k) (Y2 k r) r := by
  have h := ((((hip 1 r hr.ne').const_mul (1 / 2 : ℂ)).mul (hu k r hr)).add
    ((hm1 k r hr.ne').mul (hw1 k r hr))).add (hw2 k r hr)
  refine h.congr_deriv ?_
  simp only [Y2]; push_cast; ring

lemma hX2 (k r : ℝ) (hr : 0 < r) : HasDerivAt (X2 k) (X2d k r) r := by
  have h := ((hm1 k r hr.ne').mul (hX1 k r hr)).add (hY1 k r hr)
  refine h.congr_deriv ?_
  simp only [X2d]

lemma hph (k r : ℝ) (hr : 0 < r) : HasDerivAt (ph k) (ph k r * m1 k r) r := by
  have hs : (0 : ℝ) < Real.sqrt r := Real.sqrt_pos.2 hr
  have hsc : ((Real.sqrt r : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have he : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * k * s))
      (Complex.exp (Complex.I * k * r) * (Complex.I * k)) r := by
    have := ((hasDerivAt_ofReal_id r).const_mul (Complex.I * k)).cexp
    exact this.congr_deriv (by ring)
  have h := he.mul ((hS r hr).inv hsc)
  refine h.congr_deriv ?_
  have hrr : (r : ℂ) = ((Real.sqrt r : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  simp only [ph, m1, Pi.inv_apply]; push_cast
  rw [hrr]; field_simp; ring

lemma hphX (k r : ℝ) (hr : 0 < r) {X : ℝ → ℂ} {X' : ℂ} (hX : HasDerivAt X X' r) :
    HasDerivAt (fun s => ph k s * X s) (ph k r * (m1 k r * X r + X')) r := by
  refine ((hph k r hr).mul hX).congr_deriv ?_
  ring

lemma nb_add {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a + b‖ ≤ A + B :=
  (norm_add_le _ _).trans (add_le_add ha hb)
lemma nb_sub {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a - b‖ ≤ A + B :=
  (norm_sub_le _ _).trans (add_le_add ha hb)
lemma nb_mul {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b‖ ≤ A * B :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

lemma Xbounds (k : ℝ) (hk : 0 < k) : ∃ r0 C : ℝ, 1 ≤ r0 ∧ 0 ≤ C ∧ ∀ r, r0 ≤ r →
    ‖u k r‖ ≤ C * r⁻¹ ∧ ‖X1 k r‖ ≤ C * r⁻¹ ∧ ‖X2 k r‖ ≤ C * r⁻¹ ∧ ‖X3 k r‖ ≤ C * r⁻¹ := by
  obtain ⟨r0, K, hr0, hK, hw⟩ := wbounds k hk
  set Λ := k + 1 with hΛ
  have hΛ1 : 1 ≤ Λ := by linarith
  set B2 := (2 * Λ + 1) * K with hB2
  set B3 := 2 * Λ * B2 + 2 * K with hB3
  set Bx1 := (Λ + 1) * K with hBx1
  set By1 := K + Λ * K + B2 with hBy1
  set Bx2 := Λ * Bx1 + By1 with hBx2
  set By2 := 2 * K + Λ * B2 + B3 with hBy2
  set Bxd := Bx1 + Λ * By1 + By2 with hBxd
  set Bx3 := Λ * Bx2 + Bxd with hBx3
  have hpos : 0 ≤ B2 ∧ 0 ≤ B3 ∧ 0 ≤ Bx1 ∧ 0 ≤ By1 ∧ 0 ≤ Bx2 ∧ 0 ≤ By2 ∧ 0 ≤ Bxd ∧ 0 ≤ Bx3 := by
    refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity,
      by positivity, by positivity, by positivity⟩
  refine ⟨r0, K + Bx1 + Bx2 + Bx3, hr0, by linarith [hpos.2.2.1, hpos.2.2.2.2.1,
    hpos.2.2.2.2.2.2.2], fun r hr => ?_⟩
  have hr1 : 1 ≤ r := hr0.trans hr
  have hr0' : 0 < r := by linarith
  set ε := r⁻¹ with hε
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ hr1
  have hε0 : 0 ≤ ε := by positivity
  obtain ⟨hw0, hw1', hu'⟩ := hw r hr
  have hw1e : ‖w1 k r‖ ≤ K * ε := hw1'.trans (by
    calc K / r ^ 2 = K * ε * ε := by rw [hε]; field_simp
      _ ≤ K * ε * 1 := by gcongr
      _ = K * ε := mul_one _)
  have hue : ‖u k r‖ ≤ K * ε := by simpa [u, div_eq_mul_inv] using hu'
  have hip_le : ∀ n : ℕ, ‖((r : ℂ) ^ (n + 1))⁻¹‖ ≤ ε := fun n => by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0'.le, hε]
    exact inv_anti₀ hr0' (le_self_pow₀ hr1 (by omega))
  have hip1 : ∀ n : ℕ, ‖((r : ℂ) ^ (n + 1))⁻¹‖ ≤ 1 := fun n => (hip_le n).trans hε1
  have hm : ‖m1 k r‖ ≤ Λ := by
    have h1 : ‖Complex.I * (k : ℂ)‖ = k := by
      rw [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg hk.le, one_mul]
    have h2 : ‖(1 / 2 : ℂ) * ((r : ℂ) ^ (0 + 1))⁻¹‖ ≤ 1 := by
      have := nb_mul (show ‖(1 / 2 : ℂ)‖ ≤ 1 by norm_num) (hip1 0); linarith
    have := nb_sub (le_of_eq h1) h2
    simpa [m1, hΛ] using this
  have h2k : ‖-2 * Complex.I * (k : ℂ)‖ ≤ 2 * Λ := by
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hk.le]; norm_num; linarith
  have n4 : ‖(1 / 4 : ℂ)‖ ≤ 1 := by norm_num
  have n2 : ‖(1 / 2 : ℂ)‖ ≤ 1 := by norm_num
  have hw2e : ‖w2 k r‖ ≤ B2 * ε := by
    have e : w2 k r = -2 * Complex.I * k * w1 k r - 1 / 4 * ((r : ℂ) ^ (1 + 1))⁻¹ * w k r := by
      simp only [w2]; ring
    rw [e]
    refine (nb_sub (nb_mul h2k hw1e) (nb_mul (nb_mul n4 (hip_le 1)) hw0)).trans (le_of_eq ?_)
    rw [hB2]; ring
  have hw3e : ‖w3 k r‖ ≤ B3 * ε := by
    refine (nb_add (nb_sub (nb_mul h2k hw2e) (nb_mul (nb_mul n4 (hip1 1)) hw1e))
      (nb_mul (nb_mul n2 (hip_le 2)) hw0)).trans (le_of_eq ?_)
    rw [hB3]; ring
  have hX1e : ‖X1 k r‖ ≤ Bx1 * ε := by
    refine (nb_add (nb_mul hm hue) hw1e).trans (le_of_eq ?_)
    rw [hBx1]; ring
  have hY1e : ‖Y1 k r‖ ≤ By1 * ε := by
    refine (nb_add (nb_add (nb_mul (nb_mul n2 (hip1 1)) hue) (nb_mul hm hw1e)) hw2e).trans
      (le_of_eq ?_)
    rw [hBy1]; ring
  have hX2e : ‖X2 k r‖ ≤ Bx2 * ε := by
    refine (nb_add (nb_mul hm hX1e) hY1e).trans (le_of_eq ?_)
    rw [hBx2]; ring
  have hY2e : ‖Y2 k r‖ ≤ By2 * ε := by
    have hn : ‖-((r : ℂ) ^ (2 + 1))⁻¹‖ ≤ 1 := by rw [norm_neg]; exact hip1 2
    refine (nb_add (nb_add (nb_add (nb_mul hn hue) (nb_mul (hip1 1) hw1e)) (nb_mul hm hw2e))
      hw3e).trans (le_of_eq ?_)
    rw [hBy2]; ring
  have hXde : ‖X2d k r‖ ≤ Bxd * ε := by
    refine (nb_add (nb_add (nb_mul (nb_mul n2 (hip1 1)) hX1e) (nb_mul hm hY1e)) hY2e).trans
      (le_of_eq ?_)
    rw [hBxd]; ring
  have hX3e : ‖X3 k r‖ ≤ Bx3 * ε := by
    refine (nb_add (nb_mul hm hX2e) hXde).trans (le_of_eq ?_)
    rw [hBx3]; ring
  obtain ⟨_, _, p1, _, p2, _, _, p3⟩ := hpos
  refine ⟨hue.trans ?_, hX1e.trans ?_, hX2e.trans ?_, hX3e.trans ?_⟩ <;>
    (gcongr; linarith)

end PFF


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PFF
open PDY

noncomputable def ρ0 (k s : ℝ) : ℂ := ph k s * u k s
noncomputable def ρ1 (k s : ℝ) : ℂ := ph k s * X1 k s
noncomputable def ρ2 (k s : ℝ) : ℂ := ph k s * X2 k s
noncomputable def ρ3 (k s : ℝ) : ℂ := ph k s * X3 k s
noncomputable def P1 (k s : ℝ) : ℂ := ρ1 k s * (s : ℂ)⁻¹
noncomputable def dP1 (k s : ℝ) : ℂ := ρ2 k s * (s : ℂ)⁻¹ - ρ1 k s * ((s : ℂ) ^ 2)⁻¹
noncomputable def P2 (k s : ℝ) : ℂ := dP1 k s * (s : ℂ)⁻¹
noncomputable def dP2 (k s : ℝ) : ℂ := ρ3 k s * ((s : ℂ) ^ 2)⁻¹ - 3 * ρ2 k s * ((s : ℂ) ^ 3)⁻¹ +
  3 * ρ1 k s * ((s : ℂ) ^ 4)⁻¹
noncomputable def P3 (k s : ℝ) : ℂ := dP2 k s * (s : ℂ)⁻¹

lemma hρ0 (k r : ℝ) (hr : 0 < r) : HasDerivAt (ρ0 k) (ρ1 k r) r :=
  (hphX k r hr (hu k r hr)).congr_deriv (by simp only [ρ1, X1])
lemma hρ1 (k r : ℝ) (hr : 0 < r) : HasDerivAt (ρ1 k) (ρ2 k r) r :=
  (hphX k r hr (hX1 k r hr)).congr_deriv (by simp only [ρ2, X2])
lemma hρ2 (k r : ℝ) (hr : 0 < r) : HasDerivAt (ρ2 k) (ρ3 k r) r :=
  (hphX k r hr (hX2 k r hr)).congr_deriv (by simp only [ρ3, X3])

lemma hinv1 (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => (s : ℂ)⁻¹) (-((r : ℂ) ^ 2)⁻¹) r := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  refine ((hasDerivAt_ofReal_id r).inv hrc).congr_deriv ?_
  field_simp

lemma hP1 (k r : ℝ) (hr : 0 < r) : HasDerivAt (P1 k) (dP1 k r) r := by
  refine ((hρ1 k r hr).mul (hinv1 r hr.ne')).congr_deriv ?_
  simp only [dP1]; ring

lemma hP2 (k r : ℝ) (hr : 0 < r) : HasDerivAt (P2 k) (dP2 k r) r := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have h := ((((hρ2 k r hr).mul (hinv1 r hr.ne')).sub ((hρ1 k r hr).mul
    (hip 1 r hr.ne'))).mul (hinv1 r hr.ne'))
  have e : P2 k = fun s => (ρ2 k s * (s : ℂ)⁻¹ - ρ1 k s * ((s : ℂ) ^ (1 + 1))⁻¹) * (s : ℂ)⁻¹ := by
    funext s; simp only [P2, dP1]
  rw [e]
  refine h.congr_deriv ?_
  simp only [dP2, Pi.sub_apply, Pi.mul_apply]; push_cast; field_simp; ring

lemma Pbounds (k : ℝ) (hk : 0 < k) : ∃ r0 C : ℝ, 1 ≤ r0 ∧ 0 ≤ C ∧ ∀ r, r0 ≤ r →
    ‖ρ0 k r‖ ≤ C * (r⁻¹ * (Real.sqrt r)⁻¹) ∧ r * ‖P1 k r‖ ≤ C * (r⁻¹ * (Real.sqrt r)⁻¹) ∧
    r ^ 2 * ‖P2 k r‖ ≤ C * (r⁻¹ * (Real.sqrt r)⁻¹) ∧
    r ^ 3 * ‖P3 k r‖ ≤ C * (r⁻¹ * (Real.sqrt r)⁻¹) := by
  obtain ⟨r0, C, hr0, hC, hX⟩ := Xbounds k hk
  refine ⟨r0, 13 * C, hr0, by positivity, fun r hr => ?_⟩
  have hr1 : 1 ≤ r := hr0.trans hr
  have hr0' : 0 < r := by linarith
  obtain ⟨h0, h1, h2, h3⟩ := hX r hr
  set τ := r⁻¹ * (Real.sqrt r)⁻¹ with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hph : ‖ph k r‖ = (Real.sqrt r)⁻¹ := by
    rw [ph, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_exp]
    simp
  have hρ : ∀ X : ℂ, ‖X‖ ≤ C * r⁻¹ → ‖ph k r * X‖ ≤ C * τ := fun X hX => by
    rw [norm_mul, hph, hτ]
    calc (Real.sqrt r)⁻¹ * ‖X‖ ≤ (Real.sqrt r)⁻¹ * (C * r⁻¹) := by gcongr
      _ = C * (r⁻¹ * (Real.sqrt r)⁻¹) := by ring
  have g0 := hρ _ h0
  have g1 := hρ _ h1
  have g2 := hρ _ h2
  have g3 := hρ _ h3
  have nr : ∀ n : ℕ, ‖((r : ℂ) ^ n)⁻¹‖ = (r ^ n)⁻¹ := fun n => by
    rw [norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0'.le]
  have nr1 : ‖(r : ℂ)⁻¹‖ = r⁻¹ := by simpa using nr 1
  have hCτ : 0 ≤ C * τ := by positivity
  have hrinv : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr1
  refine ⟨by linarith [show ‖ρ0 k r‖ ≤ C * τ from g0], ?_, ?_, ?_⟩
  · simp only [P1]
    rw [norm_mul, nr1]
    calc r * (‖ρ1 k r‖ * r⁻¹) = ‖ρ1 k r‖ := by field_simp
      _ ≤ C * τ := g1
      _ ≤ 13 * C * τ := by nlinarith
  · simp only [P2, dP1]
    have e : r ^ 2 * ‖(ρ2 k r * (r : ℂ)⁻¹ - ρ1 k r * ((r : ℂ) ^ 2)⁻¹) * (r : ℂ)⁻¹‖ =
        ‖ρ2 k r - ρ1 k r * (r : ℂ)⁻¹‖ := by
      have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0'.ne'
      rw [show (ρ2 k r * (r : ℂ)⁻¹ - ρ1 k r * ((r : ℂ) ^ 2)⁻¹) * (r : ℂ)⁻¹ =
        (ρ2 k r - ρ1 k r * (r : ℂ)⁻¹) * ((r : ℂ) ^ 2)⁻¹ by field_simp, norm_mul, nr 2]
      field_simp
    rw [e]
    refine (nb_sub g2 (nb_mul g1 (le_of_eq nr1))).trans ?_
    nlinarith
  · simp only [P3, dP2]
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0'.ne'
    have e : r ^ 3 * ‖(ρ3 k r * ((r : ℂ) ^ 2)⁻¹ - 3 * ρ2 k r * ((r : ℂ) ^ 3)⁻¹ +
        3 * ρ1 k r * ((r : ℂ) ^ 4)⁻¹) * (r : ℂ)⁻¹‖ =
        ‖ρ3 k r - 3 * ρ2 k r * (r : ℂ)⁻¹ + 3 * ρ1 k r * ((r : ℂ) ^ 2)⁻¹‖ := by
      rw [show (ρ3 k r * ((r : ℂ) ^ 2)⁻¹ - 3 * ρ2 k r * ((r : ℂ) ^ 3)⁻¹ +
        3 * ρ1 k r * ((r : ℂ) ^ 4)⁻¹) * (r : ℂ)⁻¹ = (ρ3 k r - 3 * ρ2 k r * (r : ℂ)⁻¹ +
        3 * ρ1 k r * ((r : ℂ) ^ 2)⁻¹) * ((r : ℂ) ^ 3)⁻¹ by field_simp, norm_mul, nr 3]
      field_simp
    rw [e]
    have n3 : ‖(3 : ℂ)‖ ≤ 3 := by norm_num
    have hr2 : ‖((r : ℂ) ^ 2)⁻¹‖ ≤ 1 := by
      rw [nr 2]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hr1)
    refine (nb_add (nb_sub g3 (nb_mul (nb_mul n3 g2) (le_of_eq nr1)))
      (nb_mul (nb_mul n3 g1) hr2)).trans ?_
    nlinarith

end PFF


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PFF
open PDY

lemma DC.termN {p : R2 → ℝ} {y : R2} {vp : R2 → ℝ} (hp : DR p y vp) (hy : y ≠ 0)
    {q : ℝ → ℂ} {q1 : ℂ} (hq : HasDerivAt q q1 ‖y‖) :
    DC (fun x => (p x : ℂ) * q ‖x‖) y
      (fun c => (vp c : ℂ) * q ‖y‖ + (p y : ℂ) * (inner ℝ c y : ℂ) * (q1 * ((‖y‖ : ℂ))⁻¹)) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hsq : Real.sqrt (‖y‖ ^ 2) = ‖y‖ := Real.sqrt_sq (norm_nonneg y)
  have hq' : HasDerivAt (fun t => q (Real.sqrt t)) ((1 / (2 * Real.sqrt (‖y‖ ^ 2))) • q1)
      (‖y‖ ^ 2) := by
    have h1 : HasDerivAt q q1 (Real.sqrt (‖y‖ ^ 2)) := by rw [hsq]; exact hq
    exact h1.scomp (‖y‖ ^ 2) (Real.hasDerivAt_sqrt (by positivity))
  have h := DC.term hp hq'
  have e : (fun x => (p x : ℂ) * q (Real.sqrt (‖x‖ ^ 2))) = fun x => (p x : ℂ) * q ‖x‖ := by
    funext x; rw [Real.sqrt_sq (norm_nonneg x)]
  rw [e] at h
  refine h.congr (fun c => ?_)
  rw [hsq, Complex.real_smul]
  have : ((‖y‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast
  field_simp

noncomputable def M1 (k : ℝ) (y b : R2) : ℂ := ((inner ℝ b y : ℝ) : ℂ) * P1 k ‖y‖
noncomputable def M2 (k : ℝ) (y a b : R2) : ℂ := ((inner ℝ b a : ℝ) : ℂ) * P1 k ‖y‖ +
  ((inner ℝ b y * inner ℝ a y : ℝ) : ℂ) * P2 k ‖y‖
noncomputable def M3 (k : ℝ) (y c a b : R2) : ℂ := ((inner ℝ b a * inner ℝ c y : ℝ) : ℂ) * P2 k ‖y‖ +
  ((inner ℝ b c * inner ℝ a y + inner ℝ b y * inner ℝ a c : ℝ) : ℂ) * P2 k ‖y‖ +
  ((inner ℝ b y * inner ℝ a y * inner ℝ c y : ℝ) : ℂ) * P3 k ‖y‖

lemma DM0 (k : ℝ) {y : R2} (hy : y ≠ 0) :
    DC (fun x => ((1 : ℝ) : ℂ) * ρ0 k ‖x‖) y (M1 k y) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  refine (DC.termN (p := fun _ => (1 : ℝ)) (DR.const 1 y) hy (hρ0 k _ hn)).congr (fun c => ?_)
  simp only [M1, P1]; push_cast; ring

lemma DM1 (k : ℝ) {y : R2} (hy : y ≠ 0) (b : R2) :
    DC (fun x => M1 k x b) y (fun a => M2 k y a b) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  refine (DC.termN (p := fun x => inner ℝ b x) (DR.inner b y) hy (hP1 k _ hn)).congr
    (fun c => ?_)
  simp only [M2, P2]; push_cast; ring

lemma DM2 (k : ℝ) {y : R2} (hy : y ≠ 0) (a b : R2) :
    DC (fun x => M2 k x a b) y (fun c => M3 k y c a b) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  refine (DC.add (DC.termN (p := fun _ => inner ℝ b a) (DR.const _ y) hy (hP1 k _ hn))
    (DC.termN (p := fun x => inner ℝ b x * inner ℝ a x) ((DR.inner b y).mul (DR.inner a y)) hy
      (hP2 k _ hn))).congr (fun c => ?_)
  simp only [M3, P2, P3]; push_cast; ring

lemma cL_eq (k : ℝ) (hk : 0 < k) :
    cL k = (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.sqrt (2 / Real.pi) * Real.sqrt 2 = 2 / Real.sqrt Real.pi := by
    rw [← Real.sqrt_mul (by positivity), show 2 / Real.pi * 2 = 4 / Real.pi by ring,
      Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have he : Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
      Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast; ring
  have hsk : Real.sqrt (Real.pi * k) = Real.sqrt Real.pi * Real.sqrt k := Real.sqrt_mul hpi.le k
  have hsp : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hpi).ne'
  have hsk0 : (Real.sqrt k : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hk).ne'
  have h1c : (Real.sqrt (2 / Real.pi) : ℂ) * (Real.sqrt 2 : ℂ) = 2 / (Real.sqrt Real.pi : ℂ) := by
    exact_mod_cast h1
  rw [cL, he, hsk]
  push_cast
  rw [show Complex.I / (2 * (Real.sqrt k : ℂ)) * (Real.sqrt (2 / Real.pi) : ℂ) *
      ((Real.sqrt 2 : ℂ) / 2 * (1 - Complex.I)) = Complex.I * (1 - Complex.I) /
      (4 * (Real.sqrt k : ℂ)) * ((Real.sqrt (2 / Real.pi) : ℂ) * (Real.sqrt 2 : ℂ)) by ring, h1c,
    show Complex.I * (1 - Complex.I) = 1 + Complex.I by ring_nf; rw [Complex.I_sq]; ring]
  field_simp
  ring

lemma A_eq (k : ℝ) (hk : 0 < k) {z : R2} (hz : z ≠ 0) :
    2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
      Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      ((1 : ℝ) : ℂ) * ρ0 k ‖z‖ := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hs : (0 : ℝ) < Real.sqrt ‖z‖ := Real.sqrt_pos.2 hn
  have hsc : ((Real.sqrt ‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hp : 2 * Phi k z 0 = f k ‖z‖ := by
    rw [phi_eq_Qp k hk z 0 hz, sub_zero]; rfl
  have hr : ‖z‖ ^ (-(1 / 2 : ℝ)) = (Real.sqrt ‖z‖)⁻¹ := by
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (norm_nonneg z)]
  have hEE : E k ‖z‖ * Complex.exp (Complex.I * k * ‖z‖) = 1 := by
    rw [E, ← Complex.exp_add]; simp
  rw [hp, hr, ← cL_eq k hk]
  simp only [ρ0, ph, u, w]
  push_cast
  field_simp
  linear_combination (-(f k ‖z‖) * (Real.sqrt ‖z‖ : ℂ)) * hEE

lemma A_cd (k : ℝ) (hk : 0 < k) {z : R2} (hz : z ≠ 0) :
    ContDiffAt ℝ 4 (fun z => 2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
      Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z := by
  have hn : ContDiffAt ℝ 4 (fun z : R2 => ‖z‖) z := contDiffAt_norm ℝ hz
  have hc : ContDiff ℝ 4 (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have h1 : ContDiffAt ℝ 4 (fun z => Phi k z 0) z := (F_cd k hk hz).of_le (by norm_num)
  have h2 : ContDiffAt ℝ 4 (fun z : R2 => Complex.exp (Complex.I * k * ‖z‖)) z :=
    Complex.contDiff_exp.contDiffAt.comp z (contDiffAt_const.mul (hc.contDiffAt.comp z hn))
  have h3 : ContDiffAt ℝ 4 (fun z : R2 => ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z :=
    hc.contDiffAt.comp z ((Real.contDiffAt_rpow_const_of_ne (norm_ne_zero_iff.2 hz)).comp z hn)
  exact (contDiffAt_const.mul h1).sub ((contDiffAt_const.mul h2).mul h3)

noncomputable def Af (k : ℝ) : R2 → ℂ := fun z => 2 * Phi k z 0 -
  (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
    Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)

section
variable (k : ℝ) (hk : 0 < k)
include hk

lemma Af_cd {y : R2} (hy : y ≠ 0) : ContDiffAt ℝ 4 (Af k) y := A_cd k hk hy

lemma A_ev {y : R2} (hy : y ≠ 0) : Af k =ᶠ[𝓝 y] fun x => ((1 : ℝ) : ℂ) * ρ0 k ‖x‖ := by
  filter_upwards [eventually_ne_nhds hy] with x hx
  exact A_eq k hk hx

lemma dA {y : R2} (hy : y ≠ 0) (b : R2) : fderiv ℝ (Af k) y b = M1 k y b := by
  rw [(A_ev k hk hy).fderiv_eq, (DM0 k hy).fderiv_eq]

lemma ddA {y : R2} (hy : y ≠ 0) (a b : R2) :
    fderiv ℝ (fderiv ℝ (Af k)) y a b = M2 k y a b := by
  have hd := ((Af_cd k hk hy).fderiv_right (m := 3) (by norm_num)).differentiableAt (by norm_num)
  rw [← app hd b a]
  have hev : (fun y' => fderiv ℝ (Af k) y' b) =ᶠ[𝓝 y] fun y' => M1 k y' b := by
    filter_upwards [eventually_ne_nhds hy] with x hx
    exact dA k hk hx b
  rw [hev.fderiv_eq, (DM1 k hy b).fderiv_eq]

lemma dAu {y : R2} (hy : y ≠ 0) (u a : R2) :
    fderiv ℝ (fun y' => fderiv ℝ (Af k) y' u) y a = M2 k y a u := by
  have hev : (fun y' => fderiv ℝ (Af k) y' u) =ᶠ[𝓝 y] fun y' => M1 k y' u := by
    filter_upwards [eventually_ne_nhds hy] with x hx
    exact dA k hk hx u
  rw [hev.fderiv_eq, (DM1 k hy u).fderiv_eq]

lemma ddAu {y : R2} (hy : y ≠ 0) (u a b : R2) :
    fderiv ℝ (fun y'' => fderiv ℝ (fun y' => fderiv ℝ (Af k) y' u) y'') y a b = M3 k y a b u := by
  have hd := ((((Af_cd k hk hy).fderiv_right (m := 3) (by norm_num)).clm_apply
    (contDiffAt_const (c := u))).fderiv_right (m := 2) (by norm_num)).differentiableAt
    (by norm_num)
  rw [← app hd b a]
  have hev : (fun y'' => fderiv ℝ (fun y' => fderiv ℝ (Af k) y' u) y'' b) =ᶠ[𝓝 y]
      fun y'' => M2 k y'' b u := by
    filter_upwards [eventually_ne_nhds hy] with x hx
    exact dAu k hk hx u b
  rw [hev.fderiv_eq, (DM2 k hy b u).fderiv_eq]

end

lemma tq {p : ℝ} {q : ℂ} {P Q : ℝ} (hp : |p| ≤ P) (hq : ‖q‖ ≤ Q) : ‖(p : ℂ) * q‖ ≤ P * Q := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul hp hq (norm_nonneg _) ((abs_nonneg _).trans hp)

lemma Mb (k : ℝ) {y a b c : R2} {B : ℝ} (hy1 : 1 ≤ ‖y‖) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (hc : ‖c‖ ≤ 1) (h1 : ‖y‖ * ‖P1 k ‖y‖‖ ≤ B) (h2 : ‖y‖ ^ 2 * ‖P2 k ‖y‖‖ ≤ B)
    (h3 : ‖y‖ ^ 3 * ‖P3 k ‖y‖‖ ≤ B) :
    ‖M1 k y b‖ ≤ 4 * B ∧ ‖M2 k y a b‖ ≤ 4 * B ∧ ‖M3 k y c a b‖ ≤ 4 * B := by
  set r := ‖y‖ with hr
  have hr0 : 0 < r := by linarith
  have iv : ∀ v w : R2, ‖v‖ ≤ 1 → ‖w‖ ≤ 1 → |inner ℝ v w| ≤ 1 := fun v w hv hw =>
    (abs_real_inner_le_norm v w).trans (by nlinarith [norm_nonneg v, norm_nonneg w])
  have iy : ∀ v : R2, ‖v‖ ≤ 1 → |inner ℝ v y| ≤ r := fun v hv =>
    (abs_real_inner_le_norm v y).trans (by nlinarith [norm_nonneg v, norm_nonneg y])
  have p1 : 0 ≤ ‖P1 k r‖ := norm_nonneg _
  have p2 : 0 ≤ ‖P2 k r‖ := norm_nonneg _
  have hB : 0 ≤ B := le_trans (by positivity) h1
  have e1 : ‖P1 k r‖ ≤ B := by nlinarith
  have e2 : r * ‖P2 k r‖ ≤ B := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have := tq (iy b hb) (le_refl ‖P1 k r‖); simp only [M1]; nlinarith
  · have := nb_add (tq (iv b a hb ha) (le_refl ‖P1 k r‖))
      (tq (a2 (iy b hb) (iy a ha)) (le_refl ‖P2 k r‖))
    simp only [M2]; nlinarith
  · have t1 := tq (a2 (iv b a hb ha) (iy c hc)) (le_refl ‖P2 k r‖)
    have t2 := tq ((abs_add_le _ _).trans (add_le_add (a2 (iv b c hb hc) (iy a ha))
      (a2 (iy b hb) (iv a c ha hc)))) (le_refl ‖P2 k r‖)
    have t3 := tq (a2 (a2 (iy b hb) (iy a ha)) (iy c hc)) (le_refl ‖P3 k r‖)
    have := nb_add (nb_add t1 t2) t3
    simp only [M3]; nlinarith

end PFF

open PFF PDY in
theorem solution (k : ℝ) (hk : 0 < k) :
    ∃ R C : ℝ, ∀ z : R2, R ≤ |z 0| → ∀ u : R2, ‖u‖ ≤ 1 →
      ContDiffAt ℝ 4 (fun z => 2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z ∧
      ‖2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z => 2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => 2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z' => fderiv ℝ (fun z => 2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z' u) z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) ∧
      ‖fderiv ℝ (fun z'' => fderiv ℝ (fun z' => fderiv ℝ (fun z => 2 * Phi k z 0 - (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
        Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) z' u) z'') z‖ ≤ C * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨r0, C, hr0, hC, hP⟩ := Pbounds k hk
  refine ⟨r0, 4 * (C * (2 : ℝ) ^ (3 / 2 : ℝ)), fun z hz0 u hu => ?_⟩
  set r := ‖z‖ with hr
  have hrr0 : r0 ≤ r := hz0.trans (coord_le z 0)
  have hr1 : 1 ≤ r := hr0.trans hrr0
  have hr0' : 0 < r := by linarith
  have hz : z ≠ 0 := fun h => by rw [h, norm_zero] at hr; linarith
  obtain ⟨g0, g1, g2, g3⟩ := hP r hrr0
  set τ := r⁻¹ * (Real.sqrt r)⁻¹ with hτ
  have hfin : τ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) := by
    have e1 : τ = r ^ (-(3 / 2 : ℝ)) := by
      rw [hτ, Real.sqrt_eq_rpow, ← Real.rpow_neg hr0'.le, ← Real.rpow_neg_one,
        ← Real.rpow_add hr0']; norm_num
    have hle : 1 + |z 0| ≤ 2 * r := by linarith [coord_le z 0]
    have h := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 1 + |z 0|) hle
      (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    rw [Real.mul_rpow (by norm_num) hr0'.le] at h
    have h22 : (2 : ℝ) ^ (3 / 2 : ℝ) * 2 ^ (-(3 / 2) : ℝ) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; norm_num
    rw [e1]
    calc r ^ (-(3 / 2 : ℝ)) = 2 ^ (3 / 2 : ℝ) * (2 ^ (-(3 / 2) : ℝ) * r ^ (-(3 / 2 : ℝ))) := by
          rw [← mul_assoc, h22, one_mul]
      _ ≤ 2 ^ (3 / 2 : ℝ) * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) := by gcongr
  have key : 4 * (C * τ) ≤ 4 * (C * (2 : ℝ) ^ (3 / 2 : ℝ)) * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hfin hC
    nlinarith
  have hC0 : 0 ≤ 4 * (C * (2 : ℝ) ^ (3 / 2 : ℝ)) * (1 + |z 0|) ^ (-(3 / 2 : ℝ)) := by positivity
  have MB := fun (a b c : R2) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) =>
    Mb k hr1 ha hb hc g1 g2 g3
  have hCτ : 0 ≤ C * τ := by positivity
  refine ⟨A_cd k hk hz, ?_, ?_, ?_, ?_, ?_⟩
  · rw [A_eq k hk hz]
    refine le_trans ?_ key
    rw [norm_mul, Complex.norm_real, norm_one, one_mul]; linarith
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm hC0 fun b hb => ?_
    change ‖fderiv ℝ (Af k) z b‖ ≤ _
    rw [dA k hk hz b]
    exact (MB 0 b 0 (by simp) hb.le (by simp)).1.trans key
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm hC0 fun a ha => ?_
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hC0 fun b hb => ?_
    change ‖fderiv ℝ (fderiv ℝ (Af k)) z a b‖ ≤ _
    rw [ddA k hk hz a b]
    exact (MB a b 0 ha.le hb.le (by simp)).2.1.trans key
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm hC0 fun a ha => ?_
    change ‖fderiv ℝ (fun y' => fderiv ℝ (Af k) y' u) z a‖ ≤ _
    rw [dAu k hk hz u a]
    exact (MB a u 0 ha.le hu (by simp)).2.1.trans key
  · refine ContinuousLinearMap.opNorm_le_of_unit_norm hC0 fun a ha => ?_
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hC0 fun b hb => ?_
    change ‖fderiv ℝ (fun y'' => fderiv ℝ (fun y' => fderiv ℝ (Af k) y' u) y'') z a b‖ ≤ _
    rw [ddAu k hk hz u a b]
    exact (MB b u a hb.le hu ha.le).2.2.trans key
