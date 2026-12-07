-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.exercise_10_3_iii_repaired
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T22:18:23.577684+00:00
-- url     : https://prove2.me/submissions/10f9b9cf-0e2e-4597-b3b8-abd5732f3ad9

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Theorems.hex_39.hex_99.Thm_Kyprianou_Ch10_Grey_branching_remainder_tonelli
import Theorems.hex_3b.hex_33.Thm_Kyprianou_Ch10_Grey_branching_remainder_compensated
import Theorems.hex_6b.hex_0e.Thm_Kyprianou_Ch10_Grey_log_moment_kernel_scaling
import Theorems.hex_a6.hex_b2.Thm_Kyprianou_Ch10_Grey_finite_slope_iff_large_jump_first_moment
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- `Real.toNNReal` is continuous (proved from its definition, so the proof
does not depend on the `Topology/Instances/NNReal/Lemmas` file). -/
theorem ex103_continuous_toNNReal : Continuous Real.toNNReal := by
  have h : Real.toNNReal = fun r : ℝ => (⟨max r 0, le_max_right r 0⟩ : ℝ≥0) := rfl
  rw [h]
  exact Continuous.subtype_mk (continuous_id.max continuous_const) _

/-- The log-moment kernel `(e^{-l} - 1 + l) / l^2` (junk value at `l = 0`). -/
noncomputable def ex103Kern (l : ℝ) : ℝ := (Real.exp (-l) - 1 + l) / l ^ 2

/-- `g(u) = ∫₀^u (e^{-λ} - 1 + λ)/λ² dλ` as a set integral. -/
noncomputable def ex103G (u : ℝ) : ℝ := ∫ l in Set.Ioc 0 u, ex103Kern l ∂volume

theorem ex103Kern_nonneg {l : ℝ} (hl : 0 < l) : 0 ≤ ex103Kern l := by
  unfold ex103Kern
  apply div_nonneg _ (sq_nonneg l)
  have h := Real.add_one_le_exp (-l)
  linarith [Real.exp_pos (-l)]

theorem ex103Kern_le_one {l : ℝ} (hl : 0 < l) : ex103Kern l ≤ 1 := by
  unfold ex103Kern
  rcases le_total l 1 with hl1 | hl1
  · -- exp(-l) ≤ 1/(1+l), so numerator ≤ l²/(1+l)
    have hexp : Real.exp (-l) ≤ 1 / (1 + l) := by
      have h1 : (0:ℝ) < 1 + l := by linarith
      have h2 : 1 + l ≤ Real.exp l := by have h := Real.add_one_le_exp l; linarith
      rw [Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos l) h1).mpr h2
    have hnum : Real.exp (-l) - 1 + l ≤ l ^ 2 / (1 + l) := by
      have h1 : (0:ℝ) < 1 + l := by linarith
      have : l ^ 2 / (1 + l) = 1 / (1 + l) - 1 + l := by field_simp; ring
      linarith [hexp, this]
    calc (Real.exp (-l) - 1 + l) / l ^ 2 ≤ (l ^ 2 / (1 + l)) / l ^ 2 :=
          by gcongr
      _ = 1 / (1 + l) := by field_simp
      _ ≤ 1 := by
          rw [div_le_one (by linarith : (0:ℝ) < 1 + l)]; linarith
  · have hexp : Real.exp (-l) ≤ 1 := by
      rw [Real.exp_neg]
      exact inv_le_one_of_one_le₀ (by
        have := Real.add_one_le_exp l; linarith [Real.exp_pos l])
    have hnum : Real.exp (-l) - 1 + l ≤ l := by linarith
    calc (Real.exp (-l) - 1 + l) / l ^ 2 ≤ l / l ^ 2 :=
          by gcongr
      _ = 1 / l := by field_simp
      _ ≤ 1 := by rw [div_le_one hl]; linarith

theorem ex103Kern_le_inv {l : ℝ} (hl : 1 ≤ l) : ex103Kern l ≤ 1 / l := by
  have hl0 : 0 < l := by linarith
  unfold ex103Kern
  have hexp : Real.exp (-l) ≤ 1 := by
    rw [Real.exp_neg]
    exact inv_le_one_of_one_le₀ (by
      have := Real.add_one_le_exp l; linarith [Real.exp_pos l])
  have hnum : Real.exp (-l) - 1 + l ≤ l := by linarith
  calc (Real.exp (-l) - 1 + l) / l ^ 2 ≤ l / l ^ 2 :=
        by gcongr
    _ = 1 / l := by field_simp

theorem ex103Kern_measurable : Measurable ex103Kern := by
  unfold ex103Kern
  fun_prop

theorem ex103Kern_integrableOn_Ioc (u : ℝ) :
    IntegrableOn ex103Kern (Set.Ioc 0 u) volume := by
  rcases le_total u 0 with hu | hu
  · rw [Set.Ioc_eq_empty (not_lt.mpr hu)]; exact integrableOn_empty
  · apply IntegrableOn.of_bound _ (ex103Kern_measurable.aestronglyMeasurable) 1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
      rw [Real.norm_eq_abs, abs_of_nonneg (ex103Kern_nonneg hl.1)]
      exact ex103Kern_le_one hl.1
    · rw [Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top

theorem ex103G_nonneg (u : ℝ) : 0 ≤ ex103G u := by
  unfold ex103G
  exact setIntegral_nonneg measurableSet_Ioc (fun l hl => ex103Kern_nonneg hl.1)

theorem ex103G_le (u : ℝ) (hu : 0 ≤ u) : ex103G u ≤ u := by
  unfold ex103G
  calc (∫ l in Set.Ioc 0 u, ex103Kern l ∂volume)
      ≤ ∫ l in Set.Ioc 0 u, (1 : ℝ) ∂volume :=
        setIntegral_mono_on (ex103Kern_integrableOn_Ioc u)
          (integrableOn_const (hs := by
            rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
          measurableSet_Ioc (fun l hl => ex103Kern_le_one hl.1)
    _ = u := by
      rw [← intervalIntegral.integral_of_le hu, intervalIntegral.integral_const]
      simp

theorem ex103G_mono : Monotone ex103G := by
  intro a b hab
  unfold ex103G
  apply setIntegral_mono_set (ex103Kern_integrableOn_Ioc b)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    exact ex103Kern_nonneg hl.1
  · exact Filter.Eventually.of_forall fun l hl => Set.Ioc_subset_Ioc_right hab hl

theorem ex103G_measurable : Measurable ex103G := ex103G_mono.measurable

theorem ex103G_lintegral (u : ℝ) :
    (∫⁻ l in Set.Ioc 0 u, ENNReal.ofReal (ex103Kern l) ∂volume)
      = ENNReal.ofReal (ex103G u) := by
  rw [ex103G, ← ofReal_integral_eq_lintegral_ofReal (ex103Kern_integrableOn_Ioc u)]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
  exact ex103Kern_nonneg hl.1

theorem ex103G_le_log {u : ℝ} (hu : 1 ≤ u) :
    ex103G u ≤ 1 + Real.log u := by
  have hsplit : ex103G u = ex103G 1 + ∫ l in Set.Ioc 1 u, ex103Kern l ∂volume := by
    have hIoc : Set.Ioc (0:ℝ) u = Set.Ioc 0 1 ∪ Set.Ioc 1 u :=
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0:ℝ) ≤ 1) hu).symm
    have hdisj : Disjoint (Set.Ioc (0:ℝ) 1) (Set.Ioc (1:ℝ) u) :=
      Set.disjoint_left.mpr fun x hx1 hx2 => (not_lt_of_ge hx1.2 hx2.1).elim
    unfold ex103G
    rw [hIoc, setIntegral_union hdisj measurableSet_Ioc
      (ex103Kern_integrableOn_Ioc 1)
      ((ex103Kern_integrableOn_Ioc u).mono_set fun l hl => ⟨by linarith [hl.1], hl.2⟩)]
  have h1 : ex103G 1 ≤ 1 := ex103G_le 1 (by norm_num)
  have h2 : (∫ l in Set.Ioc 1 u, ex103Kern l ∂volume) ≤ Real.log u := by
    have hint : IntegrableOn (fun l : ℝ => 1 / l) (Set.Ioc 1 u) volume := by
      have hcont : ContinuousOn (fun l : ℝ => 1 / l) (Set.Icc (1:ℝ) u) := by
        have h1 : ContinuousOn (fun l : ℝ => l⁻¹) (Set.Icc (1:ℝ) u) :=
          continuousOn_inv₀.mono (fun l hl =>
            ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1) hl.1))
        exact h1.congr (fun l _ => one_div l)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hkern : IntegrableOn ex103Kern (Set.Ioc 1 u) volume :=
      (ex103Kern_integrableOn_Ioc u).mono_set fun l hl => ⟨by linarith [hl.1], hl.2⟩
    have hval : (∫ l in Set.Ioc 1 u, (1:ℝ) / l ∂volume) = Real.log u := by
      rw [← intervalIntegral.integral_of_le hu,
        integral_one_div_of_pos (by norm_num : (0:ℝ) < 1) (by linarith : (0:ℝ) < u),
        div_one]
    calc (∫ l in Set.Ioc 1 u, ex103Kern l ∂volume)
        ≤ ∫ l in Set.Ioc 1 u, (1 / l) ∂volume :=
          setIntegral_mono_on hkern hint measurableSet_Ioc
            (fun l hl => ex103Kern_le_inv hl.1.le)
      _ = Real.log u := hval
  rw [hsplit]
  linarith [h1, h2]

theorem ex103G_ge_log {u : ℝ} (hu : 2 ≤ u) :
    Real.log u - Real.log 2 - 1 / 2 ≤ ex103G u := by
  have hge : (∫ l in Set.Ioc 2 u, (l - 1) / l ^ 2 ∂volume) ≤ ex103G u := by
    calc (∫ l in Set.Ioc 2 u, (l - 1) / l ^ 2 ∂volume)
        ≤ ∫ l in Set.Ioc 2 u, ex103Kern l ∂volume := by
          have hInt1 : IntegrableOn (fun l : ℝ => (l - 1) / l ^ 2) (Set.Ioc 2 u) volume := by
            have hcont : ContinuousOn (fun l : ℝ => (l - 1) / l ^ 2)
                (Set.Icc (2:ℝ) u) := by
              apply ContinuousOn.div
              · exact continuousOn_id.sub continuousOn_const
              · exact (continuousOn_id.pow 2)
              · intro l hl
                exact pow_ne_zero 2
                  (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hl.1))
            exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
          have hkern : IntegrableOn ex103Kern (Set.Ioc 2 u) volume :=
            (ex103Kern_integrableOn_Ioc u).mono_set fun l hl => ⟨by linarith [hl.1], hl.2⟩
          exact setIntegral_mono_on hInt1 hkern measurableSet_Ioc (fun l hl => by
            unfold ex103Kern
            have hnum : l - 1 ≤ Real.exp (-l) - 1 + l := by
              have := Real.exp_pos (-l)
              linarith
            have hpos2 : (0:ℝ) < l ^ 2 := pow_pos (by linarith [hl.1] : (0:ℝ) < l) 2
            rw [div_le_iff₀ hpos2, div_mul_cancel₀ _ (ne_of_gt hpos2)]
            exact hnum)
      _ ≤ ∫ l in Set.Ioc 0 u, ex103Kern l ∂volume := by
          apply setIntegral_mono_set (ex103Kern_integrableOn_Ioc u)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
            exact ex103Kern_nonneg hl.1
          · exact Filter.Eventually.of_forall fun l hl => ⟨by linarith [hl.1], hl.2⟩
      _ = ex103G u := rfl
  have hval : (∫ l in Set.Ioc 2 u, (l - 1) / l ^ 2 ∂volume)
      = Real.log u + 1 / u - Real.log 2 - 1 / 2 := by
    have hform : (fun l : ℝ => (l - 1) / l ^ 2) = (fun l : ℝ => 1 / l - 1 / l ^ 2) := by
      funext l
      by_cases hl : l = 0
      · simp [hl]
      · field_simp
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (a := (2:ℝ)) (b := u)
      (f := fun l : ℝ => Real.log l + 1 / l)
      (f' := fun x : ℝ => 1 / x - 1 / x ^ 2) hu
      (by
        apply ContinuousOn.add
        · exact Real.continuousOn_log.mono (fun x hx =>
            ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hx.1))
        · have h1 : ContinuousOn (fun l : ℝ => l⁻¹) (Set.Icc (2:ℝ) u) :=
            continuousOn_inv₀.mono (fun x hx =>
              ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hx.1))
          exact h1.congr (fun l _ => one_div l))
      (fun x hx => by
        have hx0 : x ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hx.1.le)
        have h1 : HasDerivAt Real.log (1 / x) x := by
          simpa using Real.hasDerivAt_log hx0
        have h2 : HasDerivAt (fun l : ℝ => 1 / l) (-(1 / x ^ 2)) x := by
          simpa using (hasDerivAt_inv hx0)
        have h3 := h1.add h2
        rw [show (1:ℝ) / x + -(1 / x ^ 2) = 1 / x - 1 / x ^ 2 by ring] at h3
        exact h3)
      (by
        apply ContinuousOn.intervalIntegrable
        apply ContinuousOn.sub
        · have h1 : ContinuousOn (fun l : ℝ => l⁻¹) (Set.uIcc (2:ℝ) u) :=
            continuousOn_inv₀.mono (fun x hx => by
              rw [Set.uIcc_of_le hu] at hx
              exact ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hx.1))
          exact h1.congr (fun l _ => one_div l)
        · apply ContinuousOn.div continuousOn_const (continuousOn_id.pow 2)
          intro x hx
          rw [Set.uIcc_of_le hu] at hx
          exact pow_ne_zero 2
            (ne_of_gt (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hx.1)))
    calc (∫ l in Set.Ioc 2 u, (l - 1) / l ^ 2 ∂volume)
        = ∫ x in (2:ℝ)..u, (1 / x - 1 / x ^ 2) ∂volume := by
          rw [hform, ← intervalIntegral.integral_of_le hu]
      _ = (Real.log u + 1 / u) - (Real.log 2 + 1 / 2) := hFTC
      _ = Real.log u + 1 / u - Real.log 2 - 1 / 2 := by ring
  rw [hval] at hge
  have hu0 : (0:ℝ) < u := by linarith
  have : (0:ℝ) ≤ 1 / u := by positivity
  linarith

theorem ex103_psi_zero {T : Mechanism.Parameters} (hk : T.killing = 0) :
    Mechanism.psi T 0 = 0 := by
  simp [Mechanism.psi, Mechanism.jumpIntegrand, hk]

theorem ex103_finiteLargeJump {T : Mechanism.Parameters} {rho : ℝ}
    (hr : HasRightSlope (Mechanism.psi T) (rho : EReal)) :
    FiniteLargeJumpFirstMoment T :=
  (Kyprianou.Ch10.Grey.finite_slope_iff_large_jump_first_moment T).mp ⟨rho, hr⟩

theorem ex103_remainder_nonneg {T : Mechanism.Parameters} {rho : ℝ}
    (hk : T.killing = 0) (hr : HasRightSlope (Mechanism.psi T) (rho : EReal))
    (q : Time) : 0 ≤ Mechanism.psi T q - rho * (q : ℝ) :=
  (Kyprianou.Ch10.Grey.branching_remainder_compensated T hk
    (ex103_finiteLargeJump hr) rho hr q).2.2

/-- The Tonelli identity in real form: the lintegral of the (nonnegative)
remainder quotient equals `σ²θ/2` plus the `z * g(θz)` lintegral. -/
theorem ex103_tonelli_real {T : Mechanism.Parameters} {rho : ℝ}
    (hk : T.killing = 0) (hr : HasRightSlope (Mechanism.psi T) (rho : EReal))
    (θ : Time) :
    (∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
      ENNReal.ofReal ((Mechanism.psi T (Real.toNNReal s) - rho * s) / s ^ 2)
        ∂volume)
      = ENNReal.ofReal ((T.gaussianVariance : ℝ) * (θ : ℝ) / 2)
        + ∫⁻ z : Time, ENNReal.ofReal ((z : ℝ) * ex103G ((θ : ℝ) * (z : ℝ)))
            ∂ T.jumps := by
  rw [Kyprianou.Ch10.Grey.branching_remainder_tonelli T hk
    (ex103_finiteLargeJump hr) rho hr θ]
  congr 1
  apply lintegral_congr
  intro z
  rw [Kyprianou.Ch10.Grey.log_moment_kernel_scaling (θ : ℝ) (z : ℝ)
    (NNReal.coe_nonneg z)]
  have hG : (∫⁻ r in Set.Ioc (0 : ℝ) ((θ : ℝ) * (z : ℝ)),
        ENNReal.ofReal ((Real.exp (-r) - 1 + r) / r ^ 2) ∂volume)
      = ENNReal.ofReal (ex103G ((θ : ℝ) * (z : ℝ))) := by
    have := ex103G_lintegral ((θ : ℝ) * (z : ℝ))
    rw [← this]
    apply lintegral_congr
    intro r
    rw [ex103Kern]
  rw [hG, ← ENNReal.ofReal_mul (NNReal.coe_nonneg z)]

theorem ex103G_le_aux {u : ℝ} (hu : 0 ≤ u) {z : Time} (hz : 1 < z) :
    ex103G (u * (z : ℝ)) ≤ 1 + |Real.log u| + Real.log (z : ℝ) := by
  have hz0 : (0:ℝ) < (z : ℝ) := by exact_mod_cast hz.trans' (by norm_num)
  have hlogz : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast hz.le)
  rcases le_total 1 (u * (z : ℝ)) with h | h
  · have h1 := ex103G_le_log h
    have h2 : Real.log (u * (z : ℝ)) = Real.log u + Real.log (z : ℝ) := by
      by_cases hu0 : u = 0
      · subst hu0; rw [zero_mul] at h; norm_num at h
      · exact Real.log_mul hu0 (ne_of_gt hz0)
    rw [h2] at h1
    have := le_abs_self (Real.log u)
    linarith
  · have h1 : ex103G (u * (z : ℝ)) ≤ u * (z : ℝ) :=
      ex103G_le _ (by positivity)
    have habs : 0 ≤ |Real.log u| := abs_nonneg _
    linarith

/-- Finiteness of the `z * g(uz)` lintegral under `StageDExercises.FiniteXLogX`. -/
theorem ex103_zlintegral_finite {T : Mechanism.Parameters} {rho : ℝ}
    (hk : T.killing = 0) (hr : HasRightSlope (Mechanism.psi T) (rho : EReal))
    (hX : StageDExercises.FiniteXLogX T) (u : ℝ) (hu : 0 ≤ u) :
    (∫⁻ z : Time, ENNReal.ofReal ((z : ℝ) * ex103G (u * (z : ℝ)))
      ∂ T.jumps) < ⊤ := by
  have hM := ex103_finiteLargeJump hr
  set F : Time → ℝ≥0∞ := fun z => ENNReal.ofReal ((z : ℝ) * ex103G (u * (z : ℝ)))
    with hF
  have hFmeas : Measurable F := by
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.mul measurable_coe_nnreal_real
    apply ex103G_measurable.comp
    exact measurable_const.mul measurable_coe_nnreal_real
  rw [← lintegral_add_compl F measurableSet_Iic]
  apply ENNReal.add_lt_top.mpr
  constructor
  · -- piece over Iic 1: z * g(uz) ≤ u * z^2, controlled by second_order_integrable
    have hbound : (∫⁻ z in Set.Iic 1, F z ∂ T.jumps)
        ≤ ENNReal.ofReal u * ∫⁻ z : Time, min 1 ((z : ℝ≥0∞) ^ 2) ∂ T.jumps := by
      calc (∫⁻ z in Set.Iic 1, F z ∂ T.jumps)
          ≤ ∫⁻ z in Set.Iic 1, ENNReal.ofReal u * min 1 ((z : ℝ≥0∞) ^ 2) ∂ T.jumps := by
            apply setLIntegral_mono' measurableSet_Iic
            intro z hz
            have hz1 : (z : ℝ) ≤ 1 := by exact_mod_cast hz
            have hzg : ex103G (u * (z : ℝ)) ≤ u * (z : ℝ) :=
              ex103G_le _ (by positivity)
            have h1 : (z : ℝ) * ex103G (u * (z : ℝ)) ≤ u * (z : ℝ) ^ 2 := by
              have hzn : (0:ℝ) ≤ (z : ℝ) := NNReal.coe_nonneg z
              nlinarith [hzg, hzn, hu]
            calc F z ≤ ENNReal.ofReal (u * (z : ℝ) ^ 2) :=
                  ENNReal.ofReal_le_ofReal h1
              _ = ENNReal.ofReal u * (z : ℝ≥0∞) ^ 2 := by
                  rw [ENNReal.ofReal_mul hu, ENNReal.ofReal_pow (NNReal.coe_nonneg z),
                    ENNReal.ofReal_coe_nnreal]
              _ = ENNReal.ofReal u * min 1 ((z : ℝ≥0∞) ^ 2) := by
                  congr 1
                  rw [min_eq_right]
                  have : (z : ℝ≥0∞) ≤ 1 := by exact_mod_cast hz
                  exact pow_le_one₀ (by positivity) this
        _ = ENNReal.ofReal u * ∫⁻ z in Set.Iic 1, min 1 ((z : ℝ≥0∞) ^ 2) ∂ T.jumps :=
            lintegral_const_mul _ (by fun_prop : Measurable fun z : Time =>
              min 1 ((z : ℝ≥0∞) ^ 2))
        _ ≤ ENNReal.ofReal u * ∫⁻ z : Time, min 1 ((z : ℝ≥0∞) ^ 2) ∂ T.jumps :=
            mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral (Set.Iic (1 : Time)) _) (by positivity)
    refine lt_of_le_of_lt hbound (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact T.second_order_integrable
  · -- piece over Ioi 1: z * g(uz) ≤ z * log z + (1 + |log u|) * z
    rw [Set.compl_Iic]
    have hC : (0:ℝ) ≤ 1 + |Real.log u| := by
      have := abs_nonneg (Real.log u); linarith
    have hpoint : ∀ z ∈ Set.Ioi (1 : Time),
        F z ≤ (z : ℝ≥0∞) * ENNReal.ofReal (Real.log (z : ℝ))
          + ENNReal.ofReal (1 + |Real.log u|) * (z : ℝ≥0∞) := by
      intro z hz
      have hz1 : (1:ℝ) < (z : ℝ) := by exact_mod_cast hz
      have hzg := ex103G_le_aux hu hz
      have hzn : (0:ℝ) ≤ (z : ℝ) := NNReal.coe_nonneg z
      have hlogz : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by linarith)
      have h1 : (z : ℝ) * ex103G (u * (z : ℝ))
          ≤ (z : ℝ) * Real.log (z : ℝ) + (1 + |Real.log u|) * (z : ℝ) := by
        have h2 := mul_le_mul_of_nonneg_left hzg hzn
        linarith [h2]
      calc F z ≤ ENNReal.ofReal
            ((z : ℝ) * Real.log (z : ℝ) + (1 + |Real.log u|) * (z : ℝ)) :=
          ENNReal.ofReal_le_ofReal h1
        _ = (z : ℝ≥0∞) * ENNReal.ofReal (Real.log (z : ℝ))
            + ENNReal.ofReal (1 + |Real.log u|) * (z : ℝ≥0∞) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul hzn, ENNReal.ofReal_mul hC,
              ENNReal.ofReal_coe_nnreal]
    have hG1 : Measurable fun z : Time =>
        (z : ℝ≥0∞) * ENNReal.ofReal (Real.log (z : ℝ)) :=
      measurable_coe_nnreal_ennreal.mul
        (ENNReal.measurable_ofReal.comp (Real.measurable_log.comp
          measurable_coe_nnreal_real))
    have hG2 : Measurable fun z : Time =>
        ENNReal.ofReal (1 + |Real.log u|) * (z : ℝ≥0∞) :=
      measurable_const.mul measurable_coe_nnreal_ennreal
    have hfin2 : (∫⁻ z in Set.Ioi 1, ENNReal.ofReal (1 + |Real.log u|)
        * (z : ℝ≥0∞) ∂ T.jumps) < ⊤ := by
      rw [lintegral_const_mul _ measurable_coe_nnreal_ennreal]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      refine lt_of_le_of_lt (lintegral_mono_set (μ := T.jumps)
        (f := fun z : Time => (z : ℝ≥0∞)) (s := Set.Ioi (1 : Time))
        (t := Set.Ici (1 : Time)) (fun z hz => Set.mem_Ici.mpr (Set.mem_Ioi.mp hz).le)) hM
    calc (∫⁻ z in Set.Ioi 1, F z ∂ T.jumps)
        ≤ ∫⁻ z in Set.Ioi 1, ((z : ℝ≥0∞)
            * ENNReal.ofReal (Real.log (z : ℝ))
            + ENNReal.ofReal (1 + |Real.log u|) * (z : ℝ≥0∞)) ∂ T.jumps :=
          setLIntegral_mono' measurableSet_Ioi hpoint
      _ = (∫⁻ z in Set.Ioi 1, (z : ℝ≥0∞)
            * ENNReal.ofReal (Real.log (z : ℝ)) ∂ T.jumps)
          + ∫⁻ z in Set.Ioi 1, ENNReal.ofReal (1 + |Real.log u|)
            * (z : ℝ≥0∞) ∂ T.jumps := lintegral_add_left hG1 _
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hX, hfin2⟩

/-- Clause (A) of the repaired part iii, for one `θ`. -/
theorem ex103_clauseA {T : Mechanism.Parameters} {rho : ℝ}
    (hk : T.killing = 0) (hr : HasRightSlope (Mechanism.psi T) (rho : EReal))
    (hX : StageDExercises.FiniteXLogX T) (θ : Time) (hθ : 0 < θ) :
    let I : ℝ := ∫ s in Set.Ioc (0 : ℝ) (θ : ℝ),
      (Mechanism.psi T (Real.toNNReal s) - rho * s) / (s ^ 2) ∂ volume
    0 ≤ I ∧ I = (T.gaussianVariance : ℝ) * (θ : ℝ) / 2
      + ∫ z : Time, (z : ℝ) * ex103G ((θ : ℝ) * (z : ℝ)) ∂ T.jumps := by
  have hM := ex103_finiteLargeJump hr
  have hZfin : (∫⁻ z : Time, ENNReal.ofReal ((z : ℝ)
      * ex103G ((θ : ℝ) * (z : ℝ))) ∂ T.jumps) < ⊤ :=
    ex103_zlintegral_finite hk hr hX (θ : ℝ) (by exact_mod_cast hθ.le)
  have hLfin : (∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
      ENNReal.ofReal ((Mechanism.psi T (Real.toNNReal s) - rho * s) / s ^ 2)
        ∂volume) < ⊤ := by
    rw [ex103_tonelli_real hk hr θ]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hZfin⟩
  set f : ℝ → ℝ := fun s =>
    (Mechanism.psi T (Real.toNNReal s) - rho * s) / s ^ 2 with hf
  have hf_nonneg : ∀ s ∈ Set.Ioc (0 : ℝ) (θ : ℝ), 0 ≤ f s := by
    intro s hs
    have hs0 : 0 < s := hs.1
    have hrem := ex103_remainder_nonneg hk hr (Real.toNNReal s)
    rw [Real.coe_toNNReal s hs0.le] at hrem
    exact div_nonneg hrem (sq_nonneg s)
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 (θ : ℝ))) := by
    have hcont : ContinuousOn f (Set.Ioc 0 (θ : ℝ)) := by
      apply ContinuousOn.div
      · exact ((Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.1
          |>.comp ex103_continuous_toNNReal).continuousOn.sub
          (continuousOn_const.mul continuousOn_id)
      · exact (continuousOn_id.pow 2)
      · intro s hs
        exact pow_ne_zero 2 (ne_of_gt hs.1)
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hf_int : IntegrableOn f (Set.Ioc 0 (θ : ℝ)) volume :=
    ⟨hf_meas, by
      rw [hasFiniteIntegral_iff_ofReal]
      · exact hLfin
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hf_nonneg s hs⟩
  have hI : (∫ s in Set.Ioc (0 : ℝ) (θ : ℝ), f s ∂volume)
      = (∫⁻ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          ENNReal.ofReal (f s) ∂volume).toReal := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int]
    · congr 1
      rw [ENNReal.toReal_ofReal]
      exact setIntegral_nonneg measurableSet_Ioc hf_nonneg
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hf_nonneg s hs
  have hz_nonneg : ∀ z : Time, 0 ≤ (z : ℝ) * ex103G ((θ : ℝ) * (z : ℝ)) :=
    fun z => mul_nonneg (NNReal.coe_nonneg z)
      (ex103G_nonneg _)
  have hz_meas : AEStronglyMeasurable
      (fun z : Time => (z : ℝ) * ex103G ((θ : ℝ) * (z : ℝ))) T.jumps := by
    apply AEStronglyMeasurable.mul measurable_coe_nnreal_real.aestronglyMeasurable
    exact (ex103G_measurable.comp (measurable_const.mul
      measurable_coe_nnreal_real)).aestronglyMeasurable
  have hRHS : (∫ z : Time, (z : ℝ) * ex103G ((θ : ℝ) * (z : ℝ)) ∂ T.jumps)
      = (∫⁻ z : Time, ENNReal.ofReal ((z : ℝ)
          * ex103G ((θ : ℝ) * (z : ℝ))) ∂ T.jumps).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hz_nonneg) hz_meas
  refine ⟨setIntegral_nonneg measurableSet_Ioc hf_nonneg, ?_⟩
  show (∫ s in Set.Ioc (0 : ℝ) (θ : ℝ), f s ∂volume) = _
  rw [hI, ex103_tonelli_real hk hr θ, hRHS,
    ENNReal.toReal_add ENNReal.ofReal_ne_top (ne_of_lt hZfin),
    ENNReal.toReal_ofReal (by positivity : (0:ℝ)
      ≤ (T.gaussianVariance : ℝ) * (θ : ℝ) / 2)]

/-- Converse of the `z * g(uz)` finiteness: if the `z * g(uz)` lintegral is
finite for some `u > 0` and the large-jump first moment is finite, then
`StageDExercises.FiniteXLogX` holds. Uses `g(w) ≥ log w - log 2 - 1/2` for `w ≥ 2`. -/
theorem ex103_zlintegral_finite_implies {T : Mechanism.Parameters}
    (hM : FiniteLargeJumpFirstMoment T) {u : ℝ} (hu : 0 < u)
    (hZ : (∫⁻ z : Time, ENNReal.ofReal ((z : ℝ) * ex103G (u * (z : ℝ)))
      ∂ T.jumps) < ⊤) :
    StageDExercises.FiniteXLogX T := by
  set C : ℝ := Real.log 2 + 1 / 2 + |Real.log u|
    + max 0 (Real.log (2 / u)) with hCdef
  have hC0 : (0:ℝ) ≤ Real.log 2 + 1 / 2 := by
    have h := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    linarith
  have hC : 0 ≤ C := by
    have h2 := abs_nonneg (Real.log u)
    have h3 := le_max_left (0:ℝ) (Real.log (2 / u))
    rw [hCdef]
    linarith
  have hpt : ∀ z : Time, 1 < z →
      Real.log (z : ℝ) ≤ ex103G (u * (z : ℝ)) + C := by
    intro z hz
    rw [hCdef]
    have hz1 : (1:ℝ) < (z : ℝ) := by exact_mod_cast hz
    have hz0 : (0:ℝ) < (z : ℝ) := by linarith
    by_cases h2 : 2 ≤ u * (z : ℝ)
    · have hge := ex103G_ge_log h2
      have hlog : Real.log (u * (z : ℝ)) = Real.log u + Real.log (z : ℝ) :=
        Real.log_mul (ne_of_gt hu) (ne_of_gt hz0)
      have habs : -Real.log u ≤ |Real.log u| := neg_le_abs _
      have hmax : (0:ℝ) ≤ max 0 (Real.log (2 / u)) := le_max_left _ _
      rw [hlog] at hge
      linarith
    · have hlt : u * (z : ℝ) < 2 := lt_of_not_ge h2
      have hzg : (z : ℝ) < 2 / u := by
        rw [lt_div_iff₀ hu]
        linarith [mul_comm (z : ℝ) u]
      have hlogz : Real.log (z : ℝ) < Real.log (2 / u) :=
        Real.log_lt_log hz0 hzg
      have hg0 : 0 ≤ ex103G (u * (z : ℝ)) := ex103G_nonneg _
      have h3 : Real.log (2 / u) ≤ max 0 (Real.log (2 / u)) := le_max_right _ _
      have h4 := abs_nonneg (Real.log u)
      linarith
  have hf1 : Measurable fun z : Time =>
      ENNReal.ofReal ((z : ℝ) * ex103G (u * (z : ℝ))) :=
    ENNReal.measurable_ofReal.comp
      (measurable_coe_nnreal_real.mul
        (ex103G_measurable.comp (measurable_const.mul measurable_coe_nnreal_real)))
  have hf2 : Measurable fun z : Time =>
      ENNReal.ofReal C * (z : ℝ≥0∞) :=
    measurable_const.mul measurable_coe_nnreal_ennreal
  show (∫⁻ z in Set.Ioi (1 : Time), (z : ℝ≥0∞)
      * ENNReal.ofReal (Real.log (z : ℝ)) ∂ T.jumps) < ⊤
  have hle : (∫⁻ z in Set.Ioi (1 : Time), (z : ℝ≥0∞)
        * ENNReal.ofReal (Real.log (z : ℝ)) ∂ T.jumps)
      ≤ ∫⁻ z in Set.Ioi (1 : Time), (ENNReal.ofReal ((z : ℝ) * ex103G (u * (z : ℝ)))
          + ENNReal.ofReal C * (z : ℝ≥0∞)) ∂ T.jumps := by
    apply setLIntegral_mono' measurableSet_Ioi
    intro z hz
    have hz1 : (1:ℝ) < (z : ℝ) := by exact_mod_cast hz
    have hzn : (0:ℝ) ≤ (z : ℝ) := NNReal.coe_nonneg z
    have h1 : (z : ℝ) * Real.log (z : ℝ)
        ≤ (z : ℝ) * ex103G (u * (z : ℝ)) + C * (z : ℝ) := by
      have h2 := mul_le_mul_of_nonneg_left (hpt z hz) hzn
      rw [mul_add] at h2
      linarith [h2]
    calc (z : ℝ≥0∞) * ENNReal.ofReal (Real.log (z : ℝ))
        = ENNReal.ofReal ((z : ℝ) * Real.log (z : ℝ)) := by
          rw [← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (NNReal.coe_nonneg z)]
      _ ≤ ENNReal.ofReal ((z : ℝ) * ex103G (u * (z : ℝ)) + C * (z : ℝ)) :=
          ENNReal.ofReal_le_ofReal h1
      _ = ENNReal.ofReal ((z : ℝ) * ex103G (u * (z : ℝ)))
            + ENNReal.ofReal C * (z : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add
              (mul_nonneg (NNReal.coe_nonneg z) (ex103G_nonneg _))
              (mul_nonneg hC (NNReal.coe_nonneg z)),
            ENNReal.ofReal_mul hC, ENNReal.ofReal_coe_nnreal]
  have hfin : (∫⁻ z in Set.Ioi (1 : Time), (ENNReal.ofReal ((z : ℝ) * ex103G (u * (z : ℝ)))
          + ENNReal.ofReal C * (z : ℝ≥0∞)) ∂ T.jumps) < ⊤ := by
    rw [lintegral_add_left hf1 _]
    refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · exact lt_of_le_of_lt (setLIntegral_le_lintegral (Set.Ioi (1 : Time)) _) hZ
    · rw [lintegral_const_mul _ measurable_coe_nnreal_ennreal]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      exact lt_of_le_of_lt (lintegral_mono_set (μ := T.jumps)
        (f := fun z : Time => (z : ℝ≥0∞)) (s := Set.Ioi (1 : Time))
        (t := Set.Ici (1 : Time)) (fun z hz => Set.mem_Ici.mpr (Set.mem_Ioi.mp hz).le)) hM
  exact lt_of_le_of_lt hle hfin

/-- Pointwise comparison of the clause-(B) integrand `1/(rho s) - 1/psi(s)`
with the clause-(A) integrand `(psi(s) - rho s)/s^2`, on the window where
`rho/2 * s < psi(s) < 2 * rho * s`. -/
theorem ex103_clauseB_pointwise {T : Mechanism.Parameters} {rho : ℝ}
    {δ : Time}
    (hk : T.killing = 0) (hr : HasRightSlope (Mechanism.psi T) (rho : EReal))
    (hpos : 0 < rho)
    (hδb : ∀ q : Time, 0 < q → q < δ →
      rho / 2 * (q : ℝ) < Mechanism.psi T q
        ∧ Mechanism.psi T q < 2 * rho * (q : ℝ))
    {s : ℝ} (hs : s ∈ Set.Ioc (0 : ℝ) ((δ : ℝ) / 2)) :
    ENNReal.ofReal (1 / (rho * s) - 1 / Mechanism.psi T (Real.toNNReal s))
      ≤ ENNReal.ofReal (1 / rho ^ 2) * ENNReal.ofReal
          ((Mechanism.psi T (Real.toNNReal s) - rho * s) / s ^ 2)
    ∧ ENNReal.ofReal ((Mechanism.psi T (Real.toNNReal s) - rho * s) / s ^ 2)
      ≤ ENNReal.ofReal (2 * rho ^ 2) * ENNReal.ofReal
          (1 / (rho * s) - 1 / Mechanism.psi T (Real.toNNReal s)) := by
  have hs0 : 0 < s := hs.1
  have hqcoe : ((Real.toNNReal s : Time) : ℝ) = s := Real.coe_toNNReal s hs0.le
  have hqpos : 0 < Real.toNNReal s := Real.toNNReal_pos.mpr hs0
  have hδ0 : (0:ℝ) < (δ : ℝ) := by
    have h1 : (0:ℝ) < (δ : ℝ) / 2 := lt_of_lt_of_le hs0 hs.2
    linarith
  have hqδ : Real.toNNReal s < δ := by
    have h1 : ((Real.toNNReal s : Time) : ℝ) < (δ : ℝ) := by
      rw [hqcoe]; linarith [hs.2, hδ0]
    exact_mod_cast h1
  obtain ⟨hb1, hb2⟩ := hδb (Real.toNNReal s) hqpos hqδ
  rw [hqcoe] at hb1 hb2
  generalize hPdef : Mechanism.psi T (Real.toNNReal s) = P
  rw [hPdef] at hb1 hb2
  have hrem : rho * s ≤ P := by
    have h := ex103_remainder_nonneg hk hr (Real.toNNReal s)
    rw [hqcoe, hPdef] at h
    linarith
  have hPpos : 0 < P := by
    have h1 : (0:ℝ) < rho / 2 * s := by positivity
    linarith
  have hN : 0 ≤ P - rho * s := by linarith
  have hrs : (0:ℝ) < rho * s := mul_pos hpos hs0
  have hρ : rho ≠ 0 := ne_of_gt hpos
  have hs' : s ≠ 0 := ne_of_gt hs0
  have hP' : P ≠ 0 := ne_of_gt hPpos
  have hPne : Mechanism.psi T (Real.toNNReal s) ≠ 0 := by
    rw [hPdef]; exact hP'
  have hJ : 1 / (rho * s) - 1 / P = (P - rho * s) / ((rho * s) * P) := by
    rw [← hPdef]
    field_simp
  constructor
  · rw [hJ, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 1 / rho ^ 2)]
    apply ENNReal.ofReal_le_ofReal
    have hform : (1 / rho ^ 2) * ((P - rho * s) / s ^ 2)
        = (P - rho * s) / (rho ^ 2 * s ^ 2) := by
      field_simp
    rw [hform]
    apply div_le_div_of_nonneg_left hN (by positivity)
    nlinarith [hrem, hrs.le, hpos, hs0.le]
  · rw [hJ, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 * rho ^ 2)]
    apply ENNReal.ofReal_le_ofReal
    have hform : 2 * rho ^ 2 * ((P - rho * s) / ((rho * s) * P))
        = (P - rho * s) / (P * s / (2 * rho)) := by
      field_simp
    rw [hform]
    apply div_le_div_of_nonneg_left hN (by positivity)
    have h3 : P * s ≤ s ^ 2 * (2 * rho) := by
      have h4 : P * s < (2 * rho * s) * s := mul_lt_mul_of_pos_right hb2 hs0
      nlinarith [h4]
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2 * rho)]
    linarith [h3]

/-- Real-valued form of the right-slope limit. -/
theorem ex103_slope_real {T : Mechanism.Parameters} {rho : ℝ}
    (hk : T.killing = 0) (hr : HasRightSlope (Mechanism.psi T) (rho : EReal)) :
    Tendsto (fun q : Time => Mechanism.psi T q / (q : ℝ))
      (𝓝[>] (0 : Time)) (𝓝 rho) := by
  have h0 := ex103_psi_zero hk
  have hrw : (fun q : Time => ((Mechanism.psi T q - Mechanism.psi T 0)
        / (q : ℝ) : EReal))
      = fun q : Time => ((Mechanism.psi T q / (q : ℝ) : ℝ) : EReal) := by
    funext q
    rw [h0, EReal.coe_zero, sub_zero, EReal.coe_div]
  rw [HasRightSlope] at hr
  rw [hrw] at hr
  have h := (EReal.tendsto_toReal (a := (rho : EReal)) (by simp) (by simp)).comp hr
  simpa only [Function.comp_def, EReal.toReal_coe] using h

/-- Two-sided slope bounds near zero: eventually `rho/2 < psi(q)/q < 2*rho`. -/
theorem ex103_slope_bounds {T : Mechanism.Parameters} {rho : ℝ}
    (hk : T.killing = 0) (hr : HasRightSlope (Mechanism.psi T) (rho : EReal))
    (hpos : 0 < rho) :
    ∃ δ : Time, 0 < δ ∧ ∀ q : Time, 0 < q → q < δ →
      rho / 2 * (q : ℝ) < Mechanism.psi T q
        ∧ Mechanism.psi T q < 2 * rho * (q : ℝ) := by
  have hlim := ex103_slope_real hk hr
  have hev : ∀ᶠ q in 𝓝[>] (0 : Time),
      Mechanism.psi T q / (q : ℝ) ∈ Set.Ioo (rho / 2) (2 * rho) :=
    hlim.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hε'⟩ := hev
  refine ⟨Real.toNNReal ε, Real.toNNReal_pos.mpr hε, ?_⟩
  intro q hq hqδ
  have hqε : dist q 0 < ε := by
    rw [NNReal.dist_eq]
    simp only [NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg q)]
    have hqc : (q : ℝ) < ((Real.toNNReal ε : Time) : ℝ) := by exact_mod_cast hqδ
    rwa [Real.coe_toNNReal ε hε.le] at hqc
  obtain ⟨h1, h2⟩ := hε' hqε hq
  have hq0 : (0:ℝ) < (q : ℝ) := by exact_mod_cast hq
  constructor
  · rw [lt_div_iff₀ hq0] at h1; linarith [h1]
  · rw [div_lt_iff₀ hq0] at h2; linarith [h2]

/-- Clause (B) of the repaired part iii. -/
theorem ex103_clauseB {T : Mechanism.Parameters} {rho : ℝ}
    (hk : T.killing = 0) (hr : HasRightSlope (Mechanism.psi T) (rho : EReal))
    (hpos : 0 < rho) :
    StageDExercises.FiniteXLogX T ↔ ∃ epsilon : Time, 0 < epsilon ∧
      (∫⁻ s in Set.Ioc (0 : ℝ) (epsilon : ℝ),
        ENNReal.ofReal (1 / (rho * s)
          - 1 / Mechanism.psi T (Real.toNNReal s)) ∂ volume) < ⊤ := by
  obtain ⟨δ, hδ, hδb⟩ := ex103_slope_bounds hk hr hpos
  have hpsi_meas : Measurable fun s : ℝ =>
      Mechanism.psi T (Real.toNNReal s) :=
    ((Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.1.comp
      ex103_continuous_toNNReal).measurable
  have hKmeas : Measurable fun s : ℝ => ENNReal.ofReal
      ((Mechanism.psi T (Real.toNNReal s) - rho * s) / s ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((hpsi_meas.sub (measurable_const.mul measurable_id)).div
        (measurable_id.pow_const 2))
  set ε' : Time := Real.toNNReal ((δ : ℝ) / 2) with hε'def
  have hδ0 : (0:ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hε'coe : (ε' : ℝ) = (δ : ℝ) / 2 :=
    Real.coe_toNNReal ((δ : ℝ) / 2) (by linarith [hδ0.le])
  have hε'pos : 0 < ε' :=
    Real.toNNReal_pos.mpr (by linarith)
  have hJle : ∀ ε : ℝ, ε ≤ (ε' : ℝ) →
      (∫⁻ s in Set.Ioc 0 ε, ENNReal.ofReal (1 / (rho * s)
          - 1 / Mechanism.psi T (Real.toNNReal s)) ∂volume)
        ≤ ENNReal.ofReal (1 / rho ^ 2)
          * ∫⁻ s in Set.Ioc 0 ε, ENNReal.ofReal
              ((Mechanism.psi T (Real.toNNReal s) - rho * s) / s ^ 2)
                ∂volume := by
    intro ε hε
    rw [← lintegral_const_mul _ hKmeas]
    apply setLIntegral_mono' measurableSet_Ioc
    intro s hs
    have hs' : s ∈ Set.Ioc (0 : ℝ) ((δ : ℝ) / 2) :=
      ⟨hs.1, by rw [← hε'coe]; exact le_trans hs.2 hε⟩
    exact (ex103_clauseB_pointwise hk hr hpos hδb hs').1
  have hKle : ∀ ε : ℝ, ε ≤ (ε' : ℝ) →
      (∫⁻ s in Set.Ioc 0 ε, ENNReal.ofReal
          ((Mechanism.psi T (Real.toNNReal s) - rho * s) / s ^ 2) ∂volume)
        ≤ ENNReal.ofReal (2 * rho ^ 2)
          * ∫⁻ s in Set.Ioc 0 ε, ENNReal.ofReal (1 / (rho * s)
              - 1 / Mechanism.psi T (Real.toNNReal s)) ∂volume := by
    intro ε hε
    rw [← lintegral_const_mul _ (by
      apply ENNReal.measurable_ofReal.comp
      exact (measurable_const.div
        (measurable_const.mul measurable_id)).sub
        (measurable_const.div hpsi_meas))]
    apply setLIntegral_mono' measurableSet_Ioc
    intro s hs
    have hs' : s ∈ Set.Ioc (0 : ℝ) ((δ : ℝ) / 2) :=
      ⟨hs.1, by rw [← hε'coe]; exact le_trans hs.2 hε⟩
    exact (ex103_clauseB_pointwise hk hr hpos hδb hs').2
  constructor
  · intro hX
    refine ⟨ε', hε'pos, ?_⟩
    refine lt_of_le_of_lt (hJle (ε' : ℝ) le_rfl) ?_
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [ex103_tonelli_real hk hr ε']
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,
      ex103_zlintegral_finite hk hr hX (ε' : ℝ)
        (by exact_mod_cast hε'pos.le)⟩
  · rintro ⟨ε, hε, hJ⟩
    set ε'' : Time := min ε ε' with hε''def
    have hε''coe : (ε'' : ℝ) = min (ε : ℝ) (ε' : ℝ) := NNReal.coe_min ε ε'
    have hε''pos : 0 < ε'' := lt_min hε hε'pos
    have hJ'' : (∫⁻ s in Set.Ioc 0 (ε'' : ℝ), ENNReal.ofReal (1 / (rho * s)
        - 1 / Mechanism.psi T (Real.toNNReal s)) ∂volume) < ⊤ := by
      refine lt_of_le_of_lt (lintegral_mono_set (μ := volume)
        (f := fun s : ℝ => ENNReal.ofReal (1 / (rho * s)
          - 1 / Mechanism.psi T (Real.toNNReal s)))
        (s := Set.Ioc (0:ℝ) (ε'' : ℝ)) (t := Set.Ioc (0:ℝ) (ε : ℝ))
        (fun s hs =>
          ⟨hs.1, le_trans hs.2 (by rw [hε''coe]; exact min_le_left _ _)⟩)) hJ
    have hK'' : (∫⁻ s in Set.Ioc 0 (ε'' : ℝ), ENNReal.ofReal
        ((Mechanism.psi T (Real.toNNReal s) - rho * s) / s ^ 2) ∂volume)
        < ⊤ :=
      lt_of_le_of_lt (hKle (ε'' : ℝ) (by rw [hε''coe]; exact min_le_right _ _))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ'')
    have hZ : (∫⁻ z : Time, ENNReal.ofReal ((z : ℝ)
        * ex103G ((ε'' : ℝ) * (z : ℝ))) ∂ T.jumps) < ⊤ := by
      refine lt_of_le_of_lt ?_ hK''
      rw [ex103_tonelli_real hk hr ε'']
      exact le_add_of_nonneg_left (by positivity)
    exact ex103_zlintegral_finite_implies (ex103_finiteLargeJump hr)
      (u := (ε'' : ℝ)) (by exact_mod_cast hε''pos) hZ


theorem solution :
    ∀ (Ω : Type) (m : MeasurableSpace Ω),
      letI : MeasurableSpace Ω := m
      ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (rho : ℝ),
  HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
  ConservativePopulation Y → HasIdentifiedMechanism Y T →
  HasRightSlope (Mechanism.psi T) (rho : EReal) →
  0 ≤ rho → T.killing = 0 →
  Tendsto
    (fun θ : Time =>
      deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r)) (θ : ℝ))
    atTop atTop →
  (∃ a : Time, 0 < a ∧
    (∫⁻ s in Set.Ici (a : ℝ),
      (if 0 < Mechanism.psi T (Real.toNNReal s) then
        ENNReal.ofReal (1 / Mechanism.psi T (Real.toNNReal s))
       else (⊤ : Mass)) ∂ (volume : Measure ℝ)) < ⊤) →
    (0 < rho →
    ((Kyprianou.Ch10.StageDExercises.FiniteXLogX T → ∀ θ : Time, 0 < θ →
       let I : ℝ :=
         ∫ s in Set.Ioc (0 : ℝ) (θ : ℝ),
           (Mechanism.psi T (Real.toNNReal s) - rho * s) / (s ^ 2) ∂
             (volume : Measure ℝ)
       0 ≤ I ∧
       I = (T.gaussianVariance : ℝ) * (θ : ℝ) / 2 +
         ∫ z : Time, (z : ℝ) *
           (∫ lambda in Set.Ioc (0 : ℝ) ((θ : ℝ) * (z : ℝ)),
             (Real.exp (-lambda) - 1 + lambda) / (lambda ^ 2) ∂
               (volume : Measure ℝ)) ∂ T.jumps) ∧
     (Kyprianou.Ch10.StageDExercises.FiniteXLogX T ↔
       ∃ epsilon : Time, 0 < epsilon ∧
         (∫⁻ s in Set.Ioc (0 : ℝ) (epsilon : ℝ),
           ENNReal.ofReal
             (1 / (rho * s) -
               1 / Mechanism.psi T (Real.toNNReal s)) ∂
                 (volume : Measure ℝ)) < ⊤))) := by
  intro Ω m Y T rho _ _ _ _ _ hr _ hk _ _ hpos
  refine ⟨fun hX θ hθ => ?_, ex103_clauseB hk hr hpos⟩
  have hA := ex103_clauseA hk hr hX θ hθ
  exact hA
