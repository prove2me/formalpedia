-- Prove2me | solution 1 for TerracedZonal.Excess.eq_E4_beta_integral
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:02:08.734949+00:00
-- url     : https://prove2.me/submissions/e42a70f3-186d-44f2-8a03-3c9097045a3f

import Definitions.hex_eb.hex_34.Def_TerracedZonal_Excess_ContinuumCosts

open MeasureTheory Set

open Complex in
lemma beta_real (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    ∫ x in Ioo (0:ℝ) 1, x ^ (α - 1) * (1 - x) ^ (β - 1) = ProbabilityTheory.beta α β := by
  rw [ProbabilityTheory.beta_eq_betaIntegralReal α β hα hβ,
      betaIntegral, intervalIntegral.integral_of_le (by norm_num),
      ← integral_Ioc_eq_integral_Ioo, ← RCLike.re_to_complex, ← integral_re]
  · refine setIntegral_congr_fun measurableSet_Ioc fun x ⟨hx1, hx₂⟩ ↦ ?_
    norm_cast
    rw [← Complex.ofReal_cpow, ← Complex.ofReal_cpow, RCLike.re_to_complex]
    · norm_cast
    all_goals linarith
  convert! betaIntegral_convergent (u := α) (v := β) (by simpa) (by simpa)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by simp), IntegrableOn]

open Real in
lemma half_int : ∫ θ in Ioo 0 (π/2), (Real.cos θ ^ 2 * Real.sin θ) ^ (1/3:ℝ)
    = ProbabilityTheory.beta (2/3) (5/6) / 2 := by
  have himg : (fun θ => Real.sin θ ^ 2) '' Ioo 0 (π/2) = Ioo 0 1 := by
    ext y; constructor
    · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
      have hs := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
      have hs1 : Real.sin θ < 1 := by
        rw [← Real.sin_pi_div_two]
        exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) le_rfl h2
      exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      refine ⟨Real.arcsin (Real.sqrt y), ⟨Real.arcsin_pos.2 (Real.sqrt_pos.2 h1),
        Real.arcsin_lt_pi_div_two.2 ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' one_pos]; simpa using h2
      · simp only
        rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg y]) ?_, Real.sq_sqrt h1.le]
        rw [Real.sqrt_le_one]; exact h2.le
  have hinj : InjOn (fun θ => Real.sin θ ^ 2) (Ioo 0 (π/2)) := by
    intro a ⟨ha1, ha2⟩ b ⟨hb1, hb2⟩ hab
    have hsa := Real.sin_pos_of_pos_of_lt_pi ha1 (by linarith)
    have hsb := Real.sin_pos_of_pos_of_lt_pi hb1 (by linarith)
    have : Real.sin a = Real.sin b := by
      simp only at hab
      nlinarith
    exact Real.injOn_sin ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ this
  have hcv := integral_image_eq_integral_abs_deriv_smul (s := Ioo 0 (π/2))
    (f := fun θ => Real.sin θ ^ 2) (f' := fun θ => 2 * Real.sin θ * Real.cos θ) measurableSet_Ioo
    (fun x _ => by
      have h : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin x * Real.cos x) x := by
        exact ((Real.hasDerivAt_sin x).fun_pow 2).congr_deriv (by norm_num)
      exact h.hasDerivWithinAt) hinj
    (fun x => x ^ ((2/3:ℝ) - 1) * (1 - x) ^ ((5/6:ℝ) - 1))
  rw [himg, beta_real _ _ (by norm_num) (by norm_num)] at hcv
  rw [hcv, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ ⟨h1, h2⟩ => ?_
  have hs := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)
  have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have e1 : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by rw [← Real.cos_sq_add_sin_sq θ]; ring
  simp only [smul_eq_mul]
  rw [e1, abs_of_pos (by positivity)]
  rw [← Real.rpow_natCast (Real.sin θ) 2, ← Real.rpow_natCast (Real.cos θ) 2,
    ← Real.rpow_mul hs.le, ← Real.rpow_mul hc.le,
    Real.mul_rpow (by positivity) hs.le, ← Real.rpow_mul hc.le]
  have a1 : Real.sin θ ^ (1/3:ℝ) = Real.sin θ * Real.sin θ ^ (((2:ℕ):ℝ) * ((2/3:ℝ) - 1)) := by
    rw [show (1/3:ℝ) = 1 + ((2:ℕ):ℝ) * ((2/3:ℝ) - 1) by norm_num, Real.rpow_add hs, Real.rpow_one]
  have a2 : Real.cos θ ^ (((2:ℕ):ℝ) * (1/3:ℝ)) = Real.cos θ * Real.cos θ ^ (((2:ℕ):ℝ) * ((5/6:ℝ) - 1)) := by
    rw [show ((2:ℕ):ℝ) * (1/3:ℝ) = 1 + ((2:ℕ):ℝ) * ((5/6:ℝ) - 1) by norm_num, Real.rpow_add hc,
      Real.rpow_one]
  rw [a1, a2]; ring

open Real in
lemma full_int : (∫ θ in (0 : ℝ)..π, (Real.cos θ ^ 2 * Real.sin θ) ^ (1 / 3 : ℝ))
    = TerracedZonal.Excess.betaB := by
  set f := fun θ : ℝ => (Real.cos θ ^ 2 * Real.sin θ) ^ (1 / 3 : ℝ) with hf
  have hcont : Continuous f :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos θ ^ 2 * Real.sin θ).rpow_const
      (fun _ => Or.inr (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := π/2) (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)]
  have h2 : ∫ θ in π/2..π, f θ = ∫ θ in (0:ℝ)..π/2, f θ := by
    have := intervalIntegral.integral_comp_sub_left f π (a := 0) (b := π/2)
    rw [show π - π/2 = π/2 by ring, sub_zero] at this
    rw [← this]
    congr 1; ext x; simp [f, Real.cos_pi_sub, Real.sin_pi_sub]
  have h1 : ∫ θ in (0:ℝ)..π/2, f θ = ProbabilityTheory.beta (2/3) (5/6) / 2 := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo, half_int]
  rw [h2, h1]
  unfold TerracedZonal.Excess.betaB ProbabilityTheory.beta
  norm_num

open TerracedZonal.Excess Real in
theorem solution :
    (∫ θ in (0 : ℝ)..π, (Real.cos θ ^ 2 * Real.sin θ) ^ (1 / 3 : ℝ)) = betaB ∧
    ∀ lam : ℝ, 0 < lam → ∀ N : ℕ, 0 < N →
      (∀ θ ∈ Set.Ioo (0 : ℝ) π,
        fLam lam N θ = 3 * (Acoef N θ * Bcoef lam N θ ^ 2 / 4) ^ (1 / 3 : ℝ)) ∧
      (∫ θ in (0 : ℝ)..π, fLam lam N θ * ((N : ℝ) ^ (1 / 2 : ℝ) / C0))
        = Cfun lam * (N : ℝ) ^ (2 / 3 : ℝ) := by
  refine ⟨full_int, fun lam hlam N hN => ⟨?_, ?_⟩⟩
  · intro θ ⟨h1, h2⟩
    have hs := Real.sin_pos_of_pos_of_lt_pi h1 h2
    have hNr : (0:ℝ) < N := by exact_mod_cast hN
    have hr : (0:ℝ) < (N:ℝ) ^ (1/2:ℝ) := Real.rpow_pos_of_pos hNr _
    have ha : 0 ≤ cStretch * lam ^ 2 * C0 ^ 5 / 384 := by
      unfold cStretch C0; positivity
    have e : Acoef N θ * Bcoef lam N θ ^ 2 / 4
        = (cStretch * lam ^ 2 * C0 ^ 5 / 384) * (Real.cos θ ^ 2 * Real.sin θ) * (N:ℝ) ^ (1/2:ℝ) := by
      unfold Acoef Bcoef
      have hsq : ((N:ℝ) ^ (1/2:ℝ)) ^ 2 = N := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNr.le]; norm_num
      field_simp
      ring
    rw [e, Real.mul_rpow (by positivity) hr.le, Real.mul_rpow ha (by positivity),
      ← Real.rpow_mul hNr.le]
    unfold fLam; norm_num; ring
  · have hNr : (0:ℝ) < N := by exact_mod_cast hN
    have : (fun θ => fLam lam N θ * ((N : ℝ) ^ (1 / 2 : ℝ) / C0)) = fun θ =>
        (3 * (cStretch * lam ^ 2 * C0 ^ 5 / 384) ^ (1 / 3 : ℝ) * (N : ℝ) ^ (1 / 6 : ℝ)
          * ((N : ℝ) ^ (1 / 2 : ℝ) / C0)) * (Real.cos θ ^ 2 * Real.sin θ) ^ (1 / 3 : ℝ) := by
      ext θ; unfold fLam; ring
    rw [this, intervalIntegral.integral_const_mul, full_int]
    unfold Cfun
    have : (N:ℝ) ^ (2/3:ℝ) = (N:ℝ) ^ (1/6:ℝ) * (N:ℝ) ^ (1/2:ℝ) := by
      rw [← Real.rpow_add hNr]; norm_num
    rw [this]; ring
