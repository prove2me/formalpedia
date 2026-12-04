-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_result_9_10_whBernsteinMoments_rep_potentialLaplace_potentialOfBernstein_reciprocalCM
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-04T08:56:12.367828+00:00
-- url     : https://prove2.me/submissions/07f0ddfb-1304-44b2-9cea-7eb128dcadbd

import Mathlib
import Definitions.hex_eb.hex_0d.Def_StochasticOrders_LaplaceTransform_CompletelyMonotone_v2
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal ContDiff

/-- Laplace-type moments of the Lévy measure νH. -/
noncomputable def bernG (νH : Measure ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), x ^ m * Real.exp (-θ * x) ∂νH

/-- The Bernstein function built from (a0, d0, νH), as a Bochner integral
formula on all of ℝ (the representation hypothesis identifies it with κ
on [0, ∞)). -/
noncomputable def bernK (a0 d0 : ℝ) (νH : Measure ℝ) (θ : ℝ) : ℝ :=
  a0 + d0 * θ + ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH

/-- The m-th derivative of `bernK` on (0, ∞), in closed form. -/
noncomputable def bernD (a0 d0 : ℝ) (νH : Measure ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  if m = 0 then bernK a0 d0 νH θ
  else (if m = 1 then d0 else 0) + (-1 : ℝ) ^ (m + 1) * bernG νH m θ

/-- Polynomial growth is dominated by the exponential: for x ≥ 1,
`x ^ m * exp (-c * x) ≤ (m+1) ^ (m+1) / c ^ (m+1)`. -/
lemma exp_bound_aux (m : ℕ) {c : ℝ} (hc : 0 < c) (x : ℝ) (hx : 1 ≤ x) :
    x ^ m * Real.exp (-c * x) ≤ ((m : ℝ) + 1) ^ (m + 1) / c ^ (m + 1) := by
  have hx0 : (0 : ℝ) < x := by linarith
  have hN : ((m : ℝ) + 1) ≠ 0 := by positivity
  have key : (c * x / ((m : ℝ) + 1)) ^ (m + 1) ≤ Real.exp (c * x) := by
    have h2 : c * x / ((m : ℝ) + 1) ≤ Real.exp (c * x / ((m : ℝ) + 1)) := by
      have h := Real.add_one_le_exp (c * x / ((m : ℝ) + 1))
      have hnn : (0 : ℝ) ≤ c * x / ((m : ℝ) + 1) := by positivity
      linarith
    have h3 := pow_le_pow_left₀ (show (0 : ℝ) ≤ c * x / ((m : ℝ) + 1) by positivity) h2 (m + 1)
    have h4 : (Real.exp (c * x / ((m : ℝ) + 1))) ^ (m + 1) = Real.exp (c * x) := by
      rw [← Real.exp_nat_mul]
      congr 1
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      field_simp
    rwa [h4] at h3
  have e1 : x ^ m * Real.exp (-c * x) = x ^ m / Real.exp (c * x) := by
    rw [neg_mul, Real.exp_neg, div_eq_mul_inv]
  rw [e1, div_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div,
    le_div_iff₀ (pow_pos hc _)]
  calc x ^ m * c ^ (m + 1)
      ≤ x ^ (m + 1) * c ^ (m + 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact pow_le_pow_right₀ hx (Nat.le_succ m)
    _ = (c * x) ^ (m + 1) := by ring
    _ ≤ ((m : ℝ) + 1) ^ (m + 1) * Real.exp (c * x) := by
        have h4 : (c * x) ^ (m + 1)
            = (c * x / ((m : ℝ) + 1)) ^ (m + 1) * ((m : ℝ) + 1) ^ (m + 1) := by
          rw [← mul_pow]
          congr 1
          exact (div_mul_cancel₀ _ hN).symm
        rw [h4, mul_comm (((m : ℝ) + 1) ^ (m + 1)) (Real.exp (c * x))]
        exact mul_le_mul_of_nonneg_right key (by positivity)

/-- Pointwise domination of the moment integrands by `C * min x 1` on (0, ∞),
for exponents `m ≥ 1`. -/
lemma bernG_pointwise (νH : Measure ℝ) (m : ℕ) (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 < θ) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioi (0 : ℝ),
      x ^ m * Real.exp (-θ * x) ≤ C * min x 1 := by
  refine ⟨max 1 (((m : ℝ) + 1) ^ (m + 1) / θ ^ (m + 1)), fun x hx => ?_⟩
  have hx0 : (0 : ℝ) < x := hx
  by_cases hx1 : x ≤ 1
  · have h1 : x ^ m * Real.exp (-θ * x) ≤ x := by
      have e1 : Real.exp (-θ * x) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0.le
      have e2 : x ^ m ≤ x := by
        have h3 : x ^ (m - 1) ≤ 1 := pow_le_one₀ hx0.le hx1
        calc x ^ m = x ^ (m - 1) * x := by
              rw [← pow_succ, Nat.sub_add_cancel hm]
          _ ≤ 1 * x := by
              apply mul_le_mul_of_nonneg_right h3 hx0.le
          _ = x := one_mul _
      calc x ^ m * Real.exp (-θ * x) ≤ x ^ m * 1 :=
            mul_le_mul_of_nonneg_left e1 (pow_nonneg hx0.le m)
        _ = x ^ m := mul_one _
        _ ≤ x := e2
    have h2 : min x 1 = x := min_eq_left hx1
    calc x ^ m * Real.exp (-θ * x) ≤ x := h1
      _ = 1 * min x 1 := by rw [h2, one_mul]
      _ ≤ max 1 (((m : ℝ) + 1) ^ (m + 1) / θ ^ (m + 1)) * min x 1 :=
          mul_le_mul_of_nonneg_right (le_max_left 1 _) (by rw [h2]; exact hx0.le)
  · push_neg at hx1
    have h2 : min x 1 = 1 := min_eq_right hx1.le
    calc x ^ m * Real.exp (-θ * x)
        ≤ ((m : ℝ) + 1) ^ (m + 1) / θ ^ (m + 1) := exp_bound_aux m hθ x hx1.le
      _ = (((m : ℝ) + 1) ^ (m + 1) / θ ^ (m + 1)) * min x 1 := by rw [h2, mul_one]
      _ ≤ max 1 (((m : ℝ) + 1) ^ (m + 1) / θ ^ (m + 1)) * min x 1 :=
          mul_le_mul_of_nonneg_right (le_max_right 1 _) (by rw [h2]; exact zero_le_one)

lemma bernG_nonneg (νH : Measure ℝ) (m : ℕ) (θ : ℝ) : 0 ≤ bernG νH m θ := by
  apply setIntegral_nonneg measurableSet_Ioi
  intro x hx
  exact mul_nonneg (pow_nonneg hx.le m) (Real.exp_pos _).le

lemma bernG_int (νH : Measure ℝ)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
    (m : ℕ) (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (fun x : ℝ => x ^ m * Real.exp (-θ * x)) (Set.Ioi (0 : ℝ)) νH := by
  obtain ⟨C, hC⟩ := bernG_pointwise νH m hm hθ
  refine Integrable.mono' (hνHint.const_mul C) ?_ ?_
  · exact ((continuous_pow m).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun x hx => by
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (pow_nonneg hx.le m) (Real.exp_pos _).le)]
      exact hC x hx

/-- Differentiation under the integral sign for the moment integrals:
`d/dθ [x ↦ x^m e^{-θx}] = -x^{m+1} e^{-θx}`, integrated against νH. -/
lemma bernG_hasDeriv (νH : Measure ℝ)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
    (m : ℕ) (hm : 1 ≤ m) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (bernG νH m) (- bernG νH (m + 1) θ) θ := by
  obtain ⟨C, hC⟩ := bernG_pointwise νH (m + 1) (show 1 ≤ m + 1 by omega)
    (show (0 : ℝ) < θ / 2 by linarith)
  have hsmem : Set.Ioo (θ / 2) (θ + 1) ∈ 𝓝 θ := Ioo_mem_nhds (by linarith) (by linarith)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := νH.restrict (Set.Ioi 0))
    (F := fun θ x : ℝ => x ^ m * Real.exp (-θ * x))
    (F' := fun θ x : ℝ => -(x ^ (m + 1) * Real.exp (-θ * x)))
    (bound := fun x : ℝ => C * min x 1) (s := Set.Ioo (θ / 2) (θ + 1)) (x₀ := θ)
    hsmem
    (by filter_upwards with θ'
        exact ((continuous_pow m).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (bernG_int νH hνHint m hm hθ)
    (by exact ((continuous_pow (m + 1)).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).neg.aestronglyMeasurable)
    (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx θ' hθ' => ?_
      have hx0 : (0 : ℝ) < x := hx
      have hθ'lo : θ / 2 ≤ θ' := hθ'.1.le
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg
        (mul_nonneg (pow_nonneg hx0.le _) (Real.exp_pos _).le)]
      have hrate : x ^ (m + 1) * Real.exp (-θ' * x) ≤ x ^ (m + 1) * Real.exp (-(θ / 2) * x) := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx0.le _)
        apply Real.exp_le_exp.mpr
        have : -(θ' * x) ≤ -((θ / 2) * x) := by
          apply neg_le_neg
          exact mul_le_mul_of_nonneg_right hθ'lo hx0.le
        convert this using 1 <;> ring
      exact hrate.trans (hC x hx))
    (hνHint.const_mul C)
    (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx θ' _ => ?_
      have hx0 : (0 : ℝ) < x := hx
      have hlin : HasDerivAt (fun t : ℝ => -t * x) (-x) θ' := by
        have h := (hasDerivAt_id θ').neg.mul_const x
        rwa [neg_one_mul] at h
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t * x))
          (Real.exp (-θ' * x) * -x) θ' := hlin.exp
      have h := hexp.const_mul (x ^ m)
      have hder : x ^ m * (Real.exp (-θ' * x) * -x)
          = -(x ^ (m + 1) * Real.exp (-θ' * x)) := by ring
      rwa [hder] at h)
  have hval : (∫ a in Set.Ioi (0 : ℝ), -(a ^ (m + 1) * Real.exp (-θ * a)) ∂νH)
      = - bernG νH (m + 1) θ :=
    integral_neg (μ := νH.restrict (Set.Ioi 0))
      (fun a : ℝ => a ^ (m + 1) * Real.exp (-θ * a))
  rw [hval] at key
  exact key.2

/-- The first derivative of the Bernstein integral `∫ (1 - e^{-θx}) dνH`
is the first moment integral. -/
lemma bernJ_hasDeriv (νH : Measure ℝ)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
    {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (fun θ : ℝ => ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH)
      (bernG νH 1 θ) θ := by
  obtain ⟨C, hC⟩ := bernG_pointwise νH 1 le_rfl (show (0 : ℝ) < θ / 2 by linarith)
  have hsmem : Set.Ioo (θ / 2) (θ + 1) ∈ 𝓝 θ := Ioo_mem_nhds (by linarith) (by linarith)
  have hFint : Integrable (fun x : ℝ => 1 - Real.exp (-θ * x)) (νH.restrict (Set.Ioi 0)) := by
    refine Integrable.mono' (hνHint.const_mul (max 1 θ)) ?_ ?_
    · exact (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx => ?_
      have hx0 : (0 : ℝ) < x := hx
      have hnn : (0 : ℝ) ≤ 1 - Real.exp (-θ * x) := by
        have : Real.exp (-θ * x) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0.le
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      by_cases hx1 : x ≤ 1
      · have hle : 1 - Real.exp (-θ * x) ≤ θ * x := by
          have h := Real.add_one_le_exp (-(θ * x))
          rw [show -(θ * x) = -θ * x by ring] at h
          linarith [Real.exp_pos (-θ * x)]
        have h2 : min x 1 = x := min_eq_left hx1
        calc 1 - Real.exp (-θ * x) ≤ θ * x := hle
          _ = θ * min x 1 := by rw [h2]
          _ ≤ max 1 θ * min x 1 :=
              mul_le_mul_of_nonneg_right (le_max_right 1 θ) (by rw [h2]; exact hx0.le)
      · push_neg at hx1
        have h2 : min x 1 = 1 := min_eq_right hx1.le
        calc 1 - Real.exp (-θ * x) ≤ 1 := by
              have := Real.exp_pos (-θ * x); linarith
          _ = 1 * min x 1 := by rw [h2, mul_one]
          _ ≤ max 1 θ * min x 1 :=
              mul_le_mul_of_nonneg_right (le_max_left 1 θ) (by rw [h2]; exact zero_le_one)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := νH.restrict (Set.Ioi 0))
    (F := fun θ x : ℝ => 1 - Real.exp (-θ * x))
    (F' := fun θ x : ℝ => x * Real.exp (-θ * x))
    (bound := fun x : ℝ => C * min x 1) (s := Set.Ioo (θ / 2) (θ + 1)) (x₀ := θ)
    hsmem
    (by filter_upwards with θ'
        exact (continuous_const.sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    hFint
    (by exact (continuous_id.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
    (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx θ' hθ' => ?_
      have hx0 : (0 : ℝ) < x := hx
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hx0.le (Real.exp_pos _).le)]
      have hrate : x * Real.exp (-θ' * x) ≤ x * Real.exp (-(θ / 2) * x) := by
        apply mul_le_mul_of_nonneg_left _ hx0.le
        apply Real.exp_le_exp.mpr
        have : -(θ' * x) ≤ -((θ / 2) * x) := by
          apply neg_le_neg
          exact mul_le_mul_of_nonneg_right hθ'.1.le hx0.le
        convert this using 1 <;> ring
      exact hrate.trans (by simpa only [pow_one] using hC x hx))
    (hνHint.const_mul C)
    (by
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun x hx θ' _ => ?_
      have hlin : HasDerivAt (fun t : ℝ => -t * x) (-x) θ' := by
        have h := (hasDerivAt_id θ').neg.mul_const x
        rwa [neg_one_mul] at h
      have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t * x))
          (Real.exp (-θ' * x) * -x) θ' := hlin.exp
      have h := (hasDerivAt_const θ' (1 : ℝ)).sub hexp
      have hder : (0 : ℝ) - Real.exp (-θ' * x) * -x = x * Real.exp (-θ' * x) := by ring
      rw [hder] at h
      exact h)
  have hval : (∫ a in Set.Ioi (0 : ℝ), a * Real.exp (-θ * a) ∂νH) = bernG νH 1 θ := by
    show (∫ a in Set.Ioi (0 : ℝ), a * Real.exp (-θ * a) ∂νH)
        = ∫ a in Set.Ioi (0 : ℝ), a ^ 1 * Real.exp (-θ * a) ∂νH
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x _
    simp only [pow_one]
  rw [hval] at key
  exact key.2

lemma bernK_hasDeriv (a0 d0 : ℝ) (νH : Measure ℝ)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
    {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (bernK a0 d0 νH) (d0 + bernG νH 1 θ) θ := by
  have hJ := bernJ_hasDeriv νH hνHint hθ
  have h := ((hasDerivAt_const θ a0).add ((hasDerivAt_id θ).const_mul d0)).add hJ
  have hder : (0 + d0 * 1) + bernG νH 1 θ = d0 + bernG νH 1 θ := by ring
  rw [hder] at h
  exact h

lemma bernD_zero (a0 d0 : ℝ) (νH : Measure ℝ) :
    bernD a0 d0 νH 0 = bernK a0 d0 νH := by
  funext θ
  simp [bernD]

lemma bernD_of_pos (a0 d0 : ℝ) (νH : Measure ℝ) {m : ℕ} (hm : 1 ≤ m) :
    bernD a0 d0 νH m
      = fun θ : ℝ => (if m = 1 then d0 else 0) + (-1 : ℝ) ^ (m + 1) * bernG νH m θ := by
  funext θ
  simp [bernD, show m ≠ 0 by omega]

lemma bernD_hasDeriv (a0 d0 : ℝ) (νH : Measure ℝ)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
    (m : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    HasDerivAt (bernD a0 d0 νH m) (bernD a0 d0 νH (m + 1) θ) θ := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0
    rw [bernD_zero]
    have h1 : bernD a0 d0 νH 1 θ = d0 + bernG νH 1 θ := by
      have : bernD a0 d0 νH 1
          = fun θ : ℝ => (if (1 : ℕ) = 1 then d0 else 0) + (-1 : ℝ) ^ (1 + 1) * bernG νH 1 θ :=
        bernD_of_pos a0 d0 νH le_rfl
      rw [this]
      simp
    rw [h1]
    exact bernK_hasDeriv a0 d0 νH hνHint hθ
  · have hm : 1 ≤ m := hm0
    rw [bernD_of_pos a0 d0 νH hm]
    have hG := bernG_hasDeriv νH hνHint m hm hθ
    have h := (hasDerivAt_const θ (if m = 1 then d0 else 0)).add
      (hG.const_mul ((-1 : ℝ) ^ (m + 1)))
    have hval : bernD a0 d0 νH (m + 1) θ
        = (0 : ℝ) + (-1 : ℝ) ^ (m + 1) * (- bernG νH (m + 1) θ) := by
      have h2 : bernD a0 d0 νH (m + 1)
          = fun θ : ℝ => (if m + 1 = 1 then d0 else 0)
              + (-1 : ℝ) ^ (m + 1 + 1) * bernG νH (m + 1) θ :=
        bernD_of_pos a0 d0 νH (show 1 ≤ m + 1 by omega)
      rw [h2]
      simp only [show m + 1 ≠ 1 by omega, if_false]
      have h3 : (-1 : ℝ) ^ (m + 1 + 1) = -((-1 : ℝ) ^ (m + 1)) := by
        rw [pow_succ]
        ring
      rw [h3]
      ring
    rw [hval]
    exact h

/-- The iterated derivatives of `bernK` on (0, ∞) are given by `bernD`. -/
lemma bernK_iter (a0 d0 : ℝ) (νH : Measure ℝ)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH) :
    ∀ (m : ℕ) {θ : ℝ}, 0 < θ →
      iteratedDeriv m (bernK a0 d0 νH) θ = bernD a0 d0 νH m θ := by
  intro m
  induction m with
  | zero =>
      intro θ _
      simp [iteratedDeriv_zero, bernD]
  | succ m ih =>
      intro θ hθ
      rw [iteratedDeriv_succ]
      have heq : iteratedDeriv m (bernK a0 d0 νH) =ᶠ[𝓝 θ] bernD a0 d0 νH m :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hθ) (fun θ' hθ' => ih hθ')
      rw [heq.deriv_eq]
      exact (bernD_hasDeriv a0 d0 νH hνHint m hθ).deriv

/-- The within-(0,∞) iterated derivatives of `bernK` agree with `bernD` on (0, ∞). -/
lemma bernK_within (a0 d0 : ℝ) (νH : Measure ℝ)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH) :
    ∀ m : ℕ, Set.EqOn (iteratedDerivWithin m (bernK a0 d0 νH) (Set.Ioi 0))
      (bernD a0 d0 νH m) (Set.Ioi 0) := by
  intro m
  induction m with
  | zero =>
      intro θ _
      simp [iteratedDerivWithin_zero, bernD]
  | succ m ih =>
      intro θ hθ
      have h1 : iteratedDerivWithin (m + 1) (bernK a0 d0 νH) (Set.Ioi 0) θ
          = derivWithin (iteratedDerivWithin m (bernK a0 d0 νH) (Set.Ioi 0)) (Set.Ioi 0) θ := by
        rw [iteratedDerivWithin_succ]
      rw [h1]
      have heq : iteratedDerivWithin m (bernK a0 d0 νH) (Set.Ioi 0)
          =ᶠ[𝓝[Set.Ioi 0] θ] bernD a0 d0 νH m :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin ih
      rw [heq.derivWithin_eq (ih hθ)]
      exact (bernD_hasDeriv a0 d0 νH hνHint m hθ).hasDerivWithinAt.derivWithin
        ((isOpen_Ioi.uniqueDiffOn).uniqueDiffWithinAt hθ)

lemma bernK_contDiffOn (a0 d0 : ℝ) (νH : Measure ℝ) (hd0 : 0 ≤ d0)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH) :
    ContDiffOn ℝ (⊤ : ℕ∞) (bernK a0 d0 νH) (Set.Ioi 0) := by
  apply contDiffOn_of_differentiableOn_deriv (n := (⊤ : ℕ∞))
  intro m _
  apply DifferentiableOn.congr (f := bernD a0 d0 νH m)
  · intro θ hθ
    exact (bernD_hasDeriv a0 d0 νH hνHint m hθ).differentiableAt.differentiableWithinAt
  · intro θ hθ
    exact bernK_within a0 d0 νH hνHint m hθ

/-- Factorisation of the m-th derivative (m ≥ 1) of `bernK`:
`bernD m θ = (-1)^(m+1) * B m θ` with `B m θ ≥ 0`. -/
lemma bernD_factor (a0 d0 : ℝ) (νH : Measure ℝ) {m : ℕ} (hm : 1 ≤ m) (θ : ℝ) :
    bernD a0 d0 νH m θ
      = (-1 : ℝ) ^ (m + 1)
        * ((if m = 1 then d0 else 0) + bernG νH m θ) := by
  have h2 : bernD a0 d0 νH m
      = fun θ : ℝ => (if m = 1 then d0 else 0) + (-1 : ℝ) ^ (m + 1) * bernG νH m θ :=
    bernD_of_pos a0 d0 νH hm
  rw [h2]
  by_cases h1 : m = 1
  · subst h1
    simp
  · simp [h1, mul_add]

lemma bernB_nonneg (a0 d0 : ℝ) (νH : Measure ℝ) (hd0 : 0 ≤ d0) (m : ℕ) (θ : ℝ) :
    0 ≤ (if m = 1 then d0 else 0) + bernG νH m θ := by
  apply add_nonneg _ (bernG_nonneg νH m θ)
  split_ifs with h
  · exact hd0
  · exact le_refl 0

lemma sum_partSize (n : ℕ) (c : OrderedFinpartition n) :
    ∑ j, c.partSize j = n := by
  have hbij : Function.Bijective (fun p : Σ j, Fin (c.partSize j) => c.emb p.1 p.2) := by
    constructor
    · exact c.emb_injective
    · intro y
      obtain ⟨m, hm⟩ := c.cover y
      obtain ⟨k, hk⟩ := hm
      exact ⟨⟨m, k⟩, hk⟩
  have h := Fintype.card_congr (Equiv.ofBijective _ hbij)
  rw [Fintype.card_fin, Fintype.card_sigma] at h
  simpa using h

/-- On (0, ∞) the Bernstein function is bounded below by `a0`. -/
lemma bernK_pos (a0 d0 : ℝ) (νH : Measure ℝ) (hd0 : 0 ≤ d0)
    {θ : ℝ} (hθ : 0 < θ) : a0 ≤ bernK a0 d0 νH θ := by
  have hnn : (0 : ℝ) ≤ ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    have hx0 : (0 : ℝ) < x := hx
    have h1 : Real.exp (-θ * x) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hx0.le
    linarith
  show a0 ≤ a0 + d0 * θ + ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH
  linarith [mul_nonneg hd0 hθ.le]

/-- Iterated derivatives of the reciprocal function:
`(t ↦ t⁻¹)^{(k)} (y) = (-1)^k k! / y^{k+1}` for `y ≠ 0`. -/
lemma iteratedDeriv_inv (k : ℕ) {y : ℝ} (hy : y ≠ 0) :
    iteratedDeriv k (fun t : ℝ => t⁻¹) y
      = (-1 : ℝ) ^ k * (Nat.factorial k : ℝ) / y ^ (k + 1) := by
  induction k generalizing y with
  | zero => simp [iteratedDeriv_zero, one_div]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hne : ∀ᶠ t in 𝓝 y, t ≠ 0 := eventually_ne_nhds hy
    have hev : (iteratedDeriv k (fun t : ℝ => t⁻¹)) =ᶠ[𝓝 y]
        (fun t : ℝ => (-1 : ℝ) ^ k * (Nat.factorial k : ℝ) / t ^ (k + 1)) :=
      hne.mono fun t ht => ih ht
    rw [hev.deriv_eq]
    have h1 := ((hasDerivAt_pow (k + 1) y).inv (pow_ne_zero (k + 1) hy)).const_mul
      ((-1 : ℝ) ^ k * (Nat.factorial k : ℝ))
    have h2 := h1.deriv
    have hval : (-1 : ℝ) ^ k * (Nat.factorial k : ℝ)
          * (-(((k + 1 : ℕ) : ℝ) * y ^ (k + 1 - 1)) / (y ^ (k + 1)) ^ 2)
        = (-1 : ℝ) ^ (k + 1) * (Nat.factorial (k + 1) : ℝ) / y ^ (k + 2) := by
      simp only [Nat.add_sub_cancel]
      rw [Nat.factorial_succ]
      push_cast
      have hyk : y ^ k ≠ 0 := pow_ne_zero k hy
      have hy2 : y ^ (k + 2) ≠ 0 := pow_ne_zero _ hy
      field_simp
      ring
    exact h2.trans hval

/-- The sign condition for `θ ↦ (bernK θ)⁻¹`: every Faà di Bruno term
has sign exactly `(-1)^n`. -/
lemma sign_inv (a0 d0 : ℝ) (νH : Measure ℝ) (ha0 : 0 < a0) (hd0 : 0 ≤ d0)
    (hνHint : IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH)
    (n : ℕ) {θ : ℝ} (hθ : 0 < θ) :
    0 ≤ (-1 : ℝ) ^ n
      * iteratedDeriv n (fun t : ℝ => (bernK a0 d0 νH t)⁻¹) θ := by
  have hKpos : a0 ≤ bernK a0 d0 νH θ := bernK_pos a0 d0 νH hd0 hθ
  have hKθ : (0 : ℝ) < bernK a0 d0 νH θ := lt_of_lt_of_le ha0 hKpos
  have hcont : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (bernK a0 d0 νH) θ :=
    (bernK_contDiffOn a0 d0 νH hd0 hνHint).contDiffAt (isOpen_Ioi.mem_nhds hθ)
  have hgcont : ContDiffAt ℝ ((⊤ : ℕ∞) : ℕ∞ω) (fun y : ℝ => y⁻¹)
      (bernK a0 d0 νH θ) := contDiffAt_inv ℝ hKθ.ne'
  have hFdB := iteratedDeriv_comp_eq_sum_orderedFinpartition
    (g := fun y : ℝ => y⁻¹) (f := bernK a0 d0 νH) (x := θ)
    (n := ((⊤ : ℕ∞) : ℕ∞ω)) (i := n) hgcont hcont (by exact_mod_cast le_top)
  rw [Function.comp_def] at hFdB
  rw [hFdB, Finset.mul_sum]
  apply Finset.sum_nonneg
  intro c _
  have hprod : ∏ j, iteratedDeriv (c.partSize j) (bernK a0 d0 νH) θ
      = (-1 : ℝ) ^ (n + c.length)
        * ∏ j, ((if c.partSize j = 1 then d0 else 0) + bernG νH (c.partSize j) θ) := by
    calc ∏ j, iteratedDeriv (c.partSize j) (bernK a0 d0 νH) θ
        = ∏ j, ((-1 : ℝ) ^ (c.partSize j + 1)
            * ((if c.partSize j = 1 then d0 else 0) + bernG νH (c.partSize j) θ)) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [bernK_iter a0 d0 νH hνHint (c.partSize j) hθ,
            bernD_factor a0 d0 νH (c.partSize_pos j) θ]
      _ = (∏ j, (-1 : ℝ) ^ (c.partSize j + 1))
            * ∏ j, ((if c.partSize j = 1 then d0 else 0) + bernG νH (c.partSize j) θ) :=
          Finset.prod_mul_distrib
      _ = (-1 : ℝ) ^ (n + c.length)
            * ∏ j, ((if c.partSize j = 1 then d0 else 0) + bernG νH (c.partSize j) θ) := by
          congr 1
          rw [Finset.prod_pow_eq_pow_sum]
          congr 1
          rw [Finset.sum_add_distrib, sum_partSize n c]
          simp
  have hterm : (-1 : ℝ) ^ n
        * (iteratedDeriv c.length (fun y : ℝ => y⁻¹) (bernK a0 d0 νH θ)
          * ∏ j, iteratedDeriv (c.partSize j) (bernK a0 d0 νH) θ)
      = ((Nat.factorial c.length : ℝ) / (bernK a0 d0 νH θ) ^ (c.length + 1))
          * ∏ j, ((if c.partSize j = 1 then d0 else 0)
              + bernG νH (c.partSize j) θ) := by
    rw [iteratedDeriv_inv c.length hKθ.ne', hprod]
    have hpow : (-1 : ℝ) ^ (n + c.length) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ c.length :=
      pow_add _ _ _
    rw [hpow]
    have e1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have e2 : (-1 : ℝ) ^ c.length * (-1 : ℝ) ^ c.length = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℝ) ^ n * (((-1 : ℝ) ^ c.length * (Nat.factorial c.length : ℝ)
            / (bernK a0 d0 νH θ) ^ (c.length + 1))
          * ((-1 : ℝ) ^ n * (-1 : ℝ) ^ c.length
            * ∏ j, ((if c.partSize j = 1 then d0 else 0) + bernG νH (c.partSize j) θ)))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n)
            * ((-1 : ℝ) ^ c.length * (-1 : ℝ) ^ c.length)
            * (((Nat.factorial c.length : ℝ) / (bernK a0 d0 νH θ) ^ (c.length + 1))
              * ∏ j, ((if c.partSize j = 1 then d0 else 0)
                  + bernG νH (c.partSize j) θ)) := by ring
      _ = ((Nat.factorial c.length : ℝ) / (bernK a0 d0 νH θ) ^ (c.length + 1))
            * ∏ j, ((if c.partSize j = 1 then d0 else 0)
                + bernG νH (c.partSize j) θ) := by
          rw [e1, e2, one_mul, one_mul]
  rw [hterm]
  exact mul_nonneg
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hKθ.le _))
    (Finset.prod_nonneg fun j _ => bernB_nonneg a0 d0 νH hd0 _ θ)

theorem solution :
  ∀ (a0 d0 : ℝ) (νH : Measure ℝ) (κ : ℝ → ℝ),
    0 < a0 → 0 ≤ d0 → νH (Set.Iic 0) = 0 →
    IntegrableOn (fun x : ℝ => min x 1) (Set.Ioi (0 : ℝ)) νH →
    (∀ θ : ℝ, 0 ≤ θ → κ θ = a0 + d0 * θ +
      ∫ x in Set.Ioi (0 : ℝ), (1 - Real.exp (-θ * x)) ∂νH) →
    StochasticOrders.LaplaceTransform.CompletelyMonotone
      (fun θ : ℝ => 1 / κ θ) := by
  intro a0 d0 νH κ ha0 hd0 hνH0 hνHint hκrep
  have hEq : ∀ θ ∈ Set.Ioi (0 : ℝ), κ θ = bernK a0 d0 νH θ :=
    fun θ hθ => hκrep θ hθ.le
  refine ⟨?_, ?_⟩
  · have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun θ : ℝ => (bernK a0 d0 νH θ)⁻¹)
        (Set.Ioi 0) :=
      (bernK_contDiffOn a0 d0 νH hd0 hνHint).inv
        (fun θ hθ => ne_of_gt (lt_of_lt_of_le ha0 (bernK_pos a0 d0 νH hd0 hθ)))
    apply h1.congr
    intro θ hθ
    rw [hEq θ hθ, one_div]
  · intro n θ hθ
    have hev : (fun θ : ℝ => 1 / κ θ) =ᶠ[𝓝 θ]
        (fun θ : ℝ => (bernK a0 d0 νH θ)⁻¹) := by
      filter_upwards [Ioi_mem_nhds hθ] with t ht
      rw [hEq t ht, one_div]
    rw [hev.iteratedDeriv_eq]
    exact sign_inv a0 d0 νH ha0 hd0 hνHint n hθ
