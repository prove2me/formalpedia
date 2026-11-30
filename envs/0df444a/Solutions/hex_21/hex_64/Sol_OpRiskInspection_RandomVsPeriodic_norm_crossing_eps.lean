-- Prove2me | solution 1 for OpRiskInspection.RandomVsPeriodic.norm_crossing_eps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T16:07:10.857413+00:00
-- url     : https://prove2.me/submissions/45f66d77-3a18-4e0e-945a-c2846505a691

import Mathlib
import Definitions.hex_dd.hex_1d.Def_OpRiskInspection_RandomVsPeriodic_Normalized

namespace OpRiskInspection.RandomVsPeriodic.EPS
open OpRiskInspection.RandomVsPeriodic Real

lemma psiR_of_le {z : ℝ} (h : z ≤ 1) : psiR z = z := by unfold psiR; rw [if_pos h]
lemma psiR_of_gt {z : ℝ} (h : 1 < z) : psiR z = 1 + Real.log z := by
  unfold psiR; rw [if_neg (not_le.2 h)]

lemma psiR_le_self (z : ℝ) : psiR z ≤ z := by
  rcases le_or_gt z 1 with h | h
  · rw [psiR_of_le h]
  · rw [psiR_of_gt h]; have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < z); linarith

lemma psiR_mono : Monotone psiR := by
  intro a b hab
  rcases le_or_gt b 1 with hb | hb
  · rw [psiR_of_le hb, psiR_of_le (hab.trans hb)]; exact hab
  · rw [psiR_of_gt hb]
    rcases le_or_gt a 1 with ha | ha
    · rw [psiR_of_le ha]; have := Real.log_nonneg hb.le; linarith
    · rw [psiR_of_gt ha]; have := Real.log_le_log (by linarith) hab; linarith

/-- `(1 + log z)/z` is antitone on `[1,∞)`, in multiplied form. -/
lemma onelog_anti {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a * (1 + Real.log b) ≤ b * (1 + Real.log a) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have h1 : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_div hb0.ne' ha0.ne'] at h1
  have h2 : a * (Real.log b - Real.log a) ≤ b - a := by
    have := mul_le_mul_of_nonneg_left h1 ha0.le
    have e : a * (b / a - 1) = b - a := by field_simp
    rw [e] at this; linarith
  have h3 : 0 ≤ Real.log a := Real.log_nonneg ha
  nlinarith [mul_nonneg (sub_nonneg.2 hab) h3]

/-- `χ(z) = ψ(z)/z` is antitone, in multiplied form. -/
lemma chi_anti {z₁ z₂ : ℝ} (h1 : 0 < z₁) (h12 : z₁ ≤ z₂) :
    z₁ * psiR z₂ ≤ z₂ * psiR z₁ := by
  rcases le_or_gt z₂ 1 with hz2 | hz2
  · rw [psiR_of_le hz2, psiR_of_le (h12.trans hz2)]; ring_nf; rfl
  · rw [psiR_of_gt hz2]
    rcases le_or_gt z₁ 1 with hz1 | hz1
    · rw [psiR_of_le hz1]
      have := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < z₂)
      nlinarith
    · rw [psiR_of_gt hz1]; exact onelog_anti hz1.le h12

/-- `ψ(a) - ψ(b) ≤ log a - log b` for `0 < b ≤ a`. -/
lemma psiR_diff_le_log {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    psiR a - psiR b ≤ Real.log a - Real.log b := by
  have ha : 0 < a := lt_of_lt_of_le hb hab
  rcases le_or_gt a 1 with ha1 | ha1
  · rw [psiR_of_le ha1, psiR_of_le (hab.trans ha1)]
    -- z - log z antitone on (0,1]
    have h := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < b / a)
    rw [Real.log_div hb.ne' ha.ne'] at h
    have : (b / a - 1) * a = b - a := by field_simp
    have h2 : (Real.log b - Real.log a) * a ≤ b - a := by
      rw [← this]; exact mul_le_mul_of_nonneg_right h ha.le
    have h3 : Real.log b - Real.log a ≤ 0 := by
      have := Real.log_le_log hb hab; linarith
    nlinarith
  · rw [psiR_of_gt ha1]
    rcases le_or_gt b 1 with hb1 | hb1
    · rw [psiR_of_le hb1]; have := Real.log_le_sub_one_of_pos hb; linarith
    · rw [psiR_of_gt hb1]; linarith

/-- `H_σ(z) = (ψ z - ψ(σ z))/z` is antitone in `z`, in multiplied form. -/
lemma H_anti {σ z₁ z₂ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (h1 : 0 < z₁) (h12 : z₁ ≤ z₂) :
    z₁ * (psiR z₂ - psiR (σ * z₂)) ≤ z₂ * (psiR z₁ - psiR (σ * z₁)) := by
  have h2 : 0 < z₂ := lt_of_lt_of_le h1 h12
  have hl : Real.log σ ≤ 0 := Real.log_nonpos hσ0.le hσ1
  -- piece formulas
  have P1 : ∀ z, 0 < z → z ≤ 1 → psiR z - psiR (σ * z) = (1 - σ) * z := by
    intro z hz hz1
    rw [psiR_of_le hz1, psiR_of_le (by nlinarith)]; ring
  have P2 : ∀ z, 1 < z → σ * z ≤ 1 → psiR z - psiR (σ * z) = 1 + Real.log z - σ * z := by
    intro z hz hz1; rw [psiR_of_gt hz, psiR_of_le hz1]
  have P3 : ∀ z, 1 < σ * z → psiR z - psiR (σ * z) = - Real.log σ := by
    intro z hz
    have hz' : 1 < z := by nlinarith
    rw [psiR_of_gt hz', psiR_of_gt hz, Real.log_mul hσ0.ne' (by linarith)]; ring
  -- value at the breakpoint 1/σ: z*(-log σ)... use general bound H(z) ≤ ... by cases
  rcases le_or_gt z₂ 1 with hz2 | hz2
  · rw [P1 z₂ h2 hz2, P1 z₁ h1 (h12.trans hz2)]; ring_nf; rfl
  rcases le_or_gt (σ * z₂) 1 with hs2 | hs2
  · rw [P2 z₂ hz2 hs2]
    rcases le_or_gt z₁ 1 with hz1 | hz1
    · rw [P1 z₁ h1 hz1]
      have := Real.log_le_sub_one_of_pos h2
      nlinarith
    · have hs1 : σ * z₁ ≤ 1 := by nlinarith
      rw [P2 z₁ hz1 hs1]
      have := onelog_anti hz1.le h12
      nlinarith
  · rw [P3 z₂ hs2]
    -- compare with breakpoint w = 1/σ
    rcases le_or_gt (σ * z₁) 1 with hs1 | hs1
    · -- z₁ ≤ 1/σ < z₂ : need z₁ * (-log σ) ≤ z₂ * H-numerator(z₁)
      -- H(z₁) ≥ H(1/σ) = -σ log σ  i.e.  numerator(z₁) ≥ -σ log σ * z₁
      have key : z₁ * (-Real.log σ) * σ ≤ psiR z₁ - psiR (σ * z₁) := by
        rcases le_or_gt z₁ 1 with hz1 | hz1
        · rw [P1 z₁ h1 hz1]
          -- -σ log σ ≤ 1 - σ
          have := Real.log_le_sub_one_of_pos (inv_pos.2 hσ0)
          rw [Real.log_inv] at this
          have h' : -Real.log σ * σ ≤ (σ⁻¹ - 1) * σ := mul_le_mul_of_nonneg_right this hσ0.le
          rw [sub_mul, inv_mul_cancel₀ hσ0.ne'] at h'
          nlinarith
        · rw [P2 z₁ hz1 hs1]
          -- (1+log z₁)/z₁ - σ ≥ -σ log σ  using antitone with b = 1/σ
          have hb : z₁ ≤ σ⁻¹ := by rw [le_inv_comm₀ h1 hσ0]; rw [inv_eq_one_div, le_div_iff₀ h1]; linarith
          have := onelog_anti hz1.le hb
          rw [Real.log_inv] at this
          have hσi : σ * σ⁻¹ = 1 := mul_inv_cancel₀ hσ0.ne'
          have h := mul_le_mul_of_nonneg_left this hσ0.le
          rw [← mul_assoc σ σ⁻¹, hσi, one_mul] at h
          linarith
      have hpos : 0 ≤ -Real.log σ := by linarith
      have hσz : σ * z₂ > 1 := hs2
      nlinarith [mul_nonneg hpos h1.le]
    · rw [P3 z₁ hs1]
      have hpos : 0 ≤ -Real.log σ := by linarith
      nlinarith [mul_nonneg hpos (sub_nonneg.2 h12)]

open Real

lemma exp_le3 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp x ≤ 1 + x + x^2/2 + 2*x^3/9 := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 3) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  rw [abs_of_nonneg h0] at h
  have := (abs_le.1 h).2
  norm_num at this
  linarith

lemma exp_le4 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    exp x ≤ 1 + x + x^2/2 + x^3/6 + 5*x^4/96 := by
  have h := Real.exp_bound (x := x) (by rw [abs_of_nonneg h0]; exact h1) (n := 4) (by norm_num)
  simp [Finset.sum_range_succ, Nat.factorial] at h
  rw [abs_of_nonneg h0] at h
  have := (abs_le.1 h).2
  norm_num at this
  linarith

lemma exp_ge4 {x : ℝ} (h0 : 0 ≤ x) : 1 + x + x^2/2 + x^3/6 ≤ exp x := by
  have h := Real.sum_le_exp_of_nonneg h0 4
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  linarith

lemma exp_ge5 {x : ℝ} (h0 : 0 ≤ x) : 1 + x + x^2/2 + x^3/6 + x^4/24 ≤ exp x := by
  have h := Real.sum_le_exp_of_nonneg h0 5
  simp [Finset.sum_range_succ, Nat.factorial] at h
  norm_num at h
  linarith

/-- `U(ε) = e^ε - 1 - ε - ε² < 0` on `(0, 3/2]`. -/
lemma U_neg {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 3/2) : exp x < 1 + x + x^2 := by
  rcases le_or_gt x 1 with hx | hx
  · have := exp_le3 h0.le hx
    nlinarith [pow_pos h0 2, pow_pos h0 3]
  · have ht0 : 0 ≤ x - 1 := by linarith
    have h := exp_le3 ht0 (by linarith)
    have he := Real.exp_one_lt_d9
    have hsplit : exp x = exp 1 * exp (x - 1) := by rw [← Real.exp_add]; ring_nf
    rw [hsplit]
    have hpos : 0 < exp (x - 1) := exp_pos _
    set t := x - 1 with ht
    have hx' : x = t + 1 := by rw [ht]; ring
    rw [hx']
    have ht1 : t ≤ 1/2 := by linarith
    have : exp 1 * exp t ≤ 2.7182818286 * (1 + t + t^2/2 + 2*t^3/9) := by
      have := mul_le_mul he.le h hpos.le (by norm_num)
      linarith
    nlinarith [pow_nonneg ht0 2, pow_nonneg ht0 3, mul_nonneg ht0 (pow_nonneg ht0 2)]

lemma exp_three_halves : 4.398 < exp (3/2 : ℝ) := by
  have := exp_ge5 (x := 3/2) (by norm_num)
  norm_num at this ⊢; linarith

lemma U_deriv_pos {x : ℝ} (hx : 3/2 ≤ x) : 1 + 2 * x < exp x := by
  have h1 := exp_three_halves
  have h2 := Real.add_one_le_exp (x - 3/2)
  have hsplit : exp x = exp (3/2) * exp (x - 3/2) := by rw [← Real.exp_add]; ring_nf
  rw [hsplit]
  nlinarith

lemma U_strictMono : StrictMonoOn (fun x : ℝ => exp x - 1 - x - x^2) (Set.Ici (3/2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · fun_prop
  · intro x hx
    rw [interior_Ici] at hx
    have hd : HasDerivAt (fun x : ℝ => exp x - 1 - x - x^2) (exp x - 1 - 2 * x) x := by
      have h1 := HasDerivAt.sub_const 1 (Real.hasDerivAt_exp x)
      have h2 := HasDerivAt.fun_sub h1 (hasDerivAt_id' x)
      have h3 := HasDerivAt.fun_sub h2 (hasDerivAt_pow 2 x)
      exact h3.congr_deriv (by norm_num)
    rw [hd.deriv]
    have := U_deriv_pos (le_of_lt hx)
    linarith

/-- Single crossing of `U`. -/
lemma U_cross {a b : ℝ} (ha : 0 < a) (hab : a < b) (hU : 1 + a + a^2 ≤ exp a) :
    1 + b + b^2 < exp b := by
  have ha' : 3/2 < a := by
    by_contra h
    have := U_neg ha (not_lt.1 h); linarith
  have := U_strictMono (show a ∈ Set.Ici (3/2 : ℝ) from le_of_lt ha')
    (show b ∈ Set.Ici (3/2 : ℝ) from by simp; linarith) hab
  simp only at this
  linarith

lemma U_two : 1 + 2 + (2:ℝ)^2 < exp 2 := by
  have h := Real.exp_one_gt_d9
  have : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

/-- `W > 0` where `U ≤ 0`: `(e^x - 1)^2 < x^2 (1 + x e^x)`. -/
lemma W_pos {x : ℝ} (hx : 0 < x) (hU : exp x < 1 + x + x^2) :
    (exp x - 1)^2 < x^2 * (1 + x * exp x) := by
  set E := exp x with hE
  rcases le_or_gt 1 x with h1 | h1
  · have ha : 1 + x + x^2/2 ≤ E := Real.quadratic_le_exp_of_nonneg hx.le
    set a := 1 + x + x^2/2
    set b := 1 + x + x^2
    have key : (x^2/2) * (x^2 * (1 + x * E) - (E - 1)^2) =
        (x^2/2) * (E - a) * (b - E) + (b - E) * (3 * x^4 / 4 + x^5/2) + (E - a) * (x^3 * (x^2 - 1)) := by
      simp only [a, b]; ring
    have p1 : 0 ≤ (x^2/2) * (E - a) * (b - E) := by
      apply mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have p2 : 0 < (b - E) * (3 * x^4 / 4 + x^5/2) := mul_pos (by linarith) (by positivity)
    have p3 : 0 ≤ (E - a) * (x^3 * (x^2 - 1)) :=
      mul_nonneg (by linarith) (mul_nonneg (by positivity) (by nlinarith))
    have : 0 < (x^2/2) * (x^2 * (1 + x * E) - (E - 1)^2) := by rw [key]; linarith
    have hx2 : 0 < x^2/2 := by positivity
    have := (pos_iff_pos_of_mul_pos this).1 hx2
    linarith
  · have ha : 1 + x + x^2/2 + x^3/6 ≤ E := exp_ge4 hx.le
    have hb : E ≤ 1 + x + x^2/2 + x^3/6 + 5*x^4/96 := exp_le4 hx.le h1.le
    set a := 1 + x + x^2/2 + x^3/6
    set b := 1 + x + x^2/2 + x^3/6 + 5*x^4/96
    have key : (5*x^4/96) * (x^2 * (1 + x * E) - (E - 1)^2) =
        (5*x^4/96) * (E - a) * (b - E) + (b - E) * (x^4 * (5*x^2 + 12*x + 15)/36) +
          (E - a) * (x^4 * (3840 + 2112*x + 800*x^2 + 320*x^3 - 25*x^4)/9216) := by
      simp only [a, b]; ring
    have hx4 : 0 < x^4 := by positivity
    have q1 : 5/12 * x^4 ≤ x^4 * (5*x^2 + 12*x + 15)/36 := by nlinarith [pow_pos hx 2]
    have q2 : 5/12 * x^4 ≤ x^4 * (3840 + 2112*x + 800*x^2 + 320*x^3 - 25*x^4)/9216 := by
      have : 0 ≤ 2112*x + 800*x^2 + 320*x^3 - 25*x^4 := by
        nlinarith [pow_pos hx 2, pow_pos hx 3, pow_pos hx 4, pow_le_one₀ hx.le h1.le (n := 3)]
      nlinarith
    have p1 : 0 ≤ (5*x^4/96) * (E - a) * (b - E) :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
    have p2 : (b - E) * (5/12 * x^4) ≤ (b - E) * (x^4 * (5*x^2 + 12*x + 15)/36) :=
      mul_le_mul_of_nonneg_left q1 (by linarith)
    have p3 : (E - a) * (5/12 * x^4) ≤ (E - a) * (x^4 * (3840 + 2112*x + 800*x^2 + 320*x^3 - 25*x^4)/9216) :=
      mul_le_mul_of_nonneg_left q2 (by linarith)
    have hsum : (b - E) * (5/12 * x^4) + (E - a) * (5/12 * x^4) = (5*x^4/96) * (5/12 * x^4) := by
      simp only [a, b]; ring
    have : (5*x^4/96) * (5/12 * x^4) ≤ (5*x^4/96) * (x^2 * (1 + x * E) - (E - 1)^2) := by
      rw [key]; linarith
    have hc : 0 < 5*x^4/96 := by positivity
    have := le_of_mul_le_mul_left this hc
    nlinarith

end OpRiskInspection.RandomVsPeriodic.EPS

namespace OpRiskInspection.RandomVsPeriodic.EPS
open OpRiskInspection.RandomVsPeriodic Real

noncomputable def rho (x : ℝ) : ℝ := (1 + x) / x - (1 + x) / (exp x - 1)
noncomputable def sig (x : ℝ) : ℝ := (1 - exp (-x)) * ((1 + x) / (2 * x))

lemma expm1_pos {x : ℝ} (hx : 0 < x) : 0 < exp x - 1 := by
  linarith [Real.add_one_lt_exp hx.ne']

lemma U_neg_of_lt {x b : ℝ} (hx : 0 < x) (hxb : x < b) (hU : exp b ≤ 1 + b + b^2) :
    exp x < 1 + x + x^2 := by
  by_contra h
  have := U_cross hx hxb (not_lt.1 h); linarith

lemma rho_hasDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt rho ((1 * x - (1 + x) * 1) / x^2 -
      (1 * (exp x - 1) - (1 + x) * exp x) / (exp x - 1)^2) x := by
  have h1 := HasDerivAt.fun_div (HasDerivAt.const_add 1 (hasDerivAt_id' x)) (hasDerivAt_id' x) hx.ne'
  have h2 := HasDerivAt.fun_div (HasDerivAt.const_add 1 (hasDerivAt_id' x))
    (HasDerivAt.sub_const 1 (Real.hasDerivAt_exp x)) (expm1_pos hx).ne'
  exact HasDerivAt.fun_sub h1 h2

lemma rho_strictMonoOn {b : ℝ} (hU : exp b ≤ 1 + b + b^2) :
    StrictMonoOn rho (Set.Ioc 0 b) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc 0 b)
  · intro x hx
    exact (rho_hasDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(rho_hasDeriv hx.1).deriv]
    have hx0 := hx.1
    have hW := W_pos hx0 (U_neg_of_lt hx0 hx.2 hU)
    have he := expm1_pos hx0
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith

lemma sig_hasDeriv {x : ℝ} (hx : 0 < x) :
    HasDerivAt sig ((-(exp (-x) * -1)) * ((1 + x) / (2 * x)) +
      (1 - exp (-x)) * ((1 * (2 * x) - (1 + x) * (2 * 1)) / (2 * x)^2)) x := by
  have e1 : HasDerivAt (fun x => exp (-x)) (exp (-x) * -1) x :=
    HasDerivAt.exp (hasDerivAt_neg' x)
  have g1 := HasDerivAt.const_sub 1 e1
  have g2 := HasDerivAt.fun_div (HasDerivAt.const_add 1 (hasDerivAt_id' x))
    (HasDerivAt.const_mul 2 (hasDerivAt_id' x)) (by positivity : (2:ℝ) * x ≠ 0)
  exact HasDerivAt.fun_mul g1 g2

lemma sig_monotoneOn {b : ℝ} (hU : exp b ≤ 1 + b + b^2) :
    MonotoneOn sig (Set.Ioc 0 b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 b)
  · intro x hx
    exact (sig_hasDeriv hx.1).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (sig_hasDeriv hx.1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(sig_hasDeriv hx.1).deriv]
    have hx0 := hx.1
    have hUx := U_neg_of_lt hx0 hx.2 hU
    set y := exp (-x) with hy
    have hyp : 0 < y := exp_pos _
    have hey : exp x * y = 1 := by rw [hy, ← Real.exp_add]; simp
    have h1 : 1 ≤ (1 + x + x^2) * y := by nlinarith
    have e : (-(y * -1)) * ((1 + x) / (2 * x)) +
        (1 - y) * ((1 * (2 * x) - (1 + x) * (2 * 1)) / (2 * x)^2) =
        ((1 + x + x^2) * y - 1) / (2 * x^2) := by
      field_simp; ring
    rw [e]; apply div_nonneg (by linarith) (by positivity)

lemma sig_le_one {x : ℝ} (hx : 0 < x) : sig x ≤ 1 := by
  unfold sig
  have hy := Real.add_one_le_exp (-x)
  have hyp : 0 < exp (-x) := exp_pos _
  rw [mul_div_assoc', div_le_one (by positivity)]
  rcases le_or_gt 1 x with h | h
  · nlinarith
  · nlinarith

lemma sig_ge_half {x : ℝ} (hx : 0 < x) : 1/2 ≤ sig x := by
  unfold sig
  have h1 := Real.add_one_le_exp x
  have hey : exp x * exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have hyp : 0 < exp (-x) := exp_pos _
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  nlinarith

/-- `γ = 1 - φ + log σ > 0` where `U > 0`. -/
lemma gamma_pos {x : ℝ} (hx : 0 < x) (hU : 1 + x + x^2 < exp x) :
    0 < 1 - x / (exp x - 1) + Real.log (sig x) := by
  have hx1 : 3/2 < x := by
    by_contra h; have := U_neg hx (not_lt.1 h); linarith
  set E := exp x with hE
  have he : 0 < E - 1 := expm1_pos hx
  have h1 : x / (E - 1) < 1 / (1 + x) := by
    rw [div_lt_div_iff₀ he (by positivity)]; nlinarith
  have hσ0 : 0 < sig x := lt_of_lt_of_le (by norm_num) (sig_ge_half hx)
  have h2 : (1 + x)^2 / (2 * (1 + x + x^2)) < sig x := by
    unfold sig
    have hey : E * exp (-x) = 1 := by rw [hE, ← Real.exp_add]; simp
    have hyp : 0 < exp (-x) := exp_pos _
    have hy : exp (-x) * (1 + x + x^2) < 1 := by nlinarith
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hx (by positivity : (0:ℝ) < 1 + x)]
  have h3 := Real.one_sub_inv_le_log_of_pos hσ0
  have h4 : (sig x)⁻¹ < 2 * (1 + x + x^2) / (1 + x)^2 := by
    have := inv_strictAnti₀ (by positivity) h2
    rwa [inv_div] at this
  have h5 : 1 - 1 / (1 + x) + (1 - 2 * (1 + x + x^2) / (1 + x)^2) = (x - 1) / (1 + x)^2 := by
    field_simp; ring
  have h6 : 0 < (x - 1) / (1 + x)^2 := div_pos (by linarith) (by positivity)
  linarith

lemma rho_eq {x : ℝ} (hx : 0 < x) :
    rho x = (1 - x / (exp x - 1)) / (x / (1 + x)) := by
  unfold rho
  have := expm1_pos hx
  field_simp

lemma sig_mul {x : ℝ} (hx : 0 < x) (β : ℝ) :
    β * (1 - exp (-x)) / 2 = sig x * (β * (x / (1 + x))) := by
  unfold sig; field_simp

lemma s_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) : a / (1 + a) < b / (1 + b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith

lemma lt_of_U_pos {β ε : ℝ} (hβ : 1 < β) (hε : 0 < ε) (hU : 1 + ε + ε^2 < exp ε) :
    costR β ε < costD β ε := by
  unfold costD costR
  have hs : 0 < ε / (1 + ε) := by positivity
  have he := expm1_pos hε
  have hA : ε / (1 + ε) < 1 - ε / (exp ε - 1) := by
    rw [lt_sub_iff_add_lt, div_add_div _ _ (by positivity) he.ne', div_lt_one (by positivity)]
    nlinarith
  apply lt_min
  · unfold cost0D
    have := psiR_le_self (β * (ε / (1 + ε)))
    nlinarith
  · unfold costAD
    rw [sig_mul hε]
    have hσ0 : 0 < sig ε := lt_of_lt_of_le (by norm_num) (sig_ge_half hε)
    have hz : 0 < β * (ε / (1 + ε)) := by positivity
    have hd := psiR_diff_le_log (mul_pos hσ0 hz) (by nlinarith [sig_le_one hε] :
      sig ε * (β * (ε / (1 + ε))) ≤ β * (ε / (1 + ε)))
    rw [Real.log_mul hσ0.ne' hz.ne'] at hd
    have := gamma_pos hε hU
    linarith

lemma step {β a b : ℝ} (hβ : 1 < β) (ha : 0 < a) (hab : a < b) (hU : exp b ≤ 1 + b + b^2)
    (h0 : costR β a ≤ cost0D β a) (h1 : costR β a ≤ costAD β a) :
    costR β b < cost0D β b ∧ costR β b < costAD β b := by
  have hb : 0 < b := ha.trans hab
  have ha' : a ∈ Set.Ioc 0 b := ⟨ha, hab.le⟩
  have hb' : b ∈ Set.Ioc 0 b := ⟨hb, le_rfl⟩
  have hrho := rho_strictMonoOn hU ha' hb' hab
  rw [rho_eq ha, rho_eq hb] at hrho
  unfold costR cost0D costAD at *
  rw [sig_mul ha] at h1
  rw [sig_mul hb]
  have hσ1 : 0 < sig a := lt_of_lt_of_le (by norm_num) (sig_ge_half ha)
  have hσm : sig a ≤ sig b := sig_monotoneOn hU ha' hb' hab.le
  have hσ1le := sig_le_one ha
  set s1 := a / (1 + a)
  set s2 := b / (1 + b)
  set A1 := 1 - a / (exp a - 1)
  set A2 := 1 - b / (exp b - 1)
  have hs1 : 0 < s1 := by positivity
  have hs2 : 0 < s2 := by positivity
  have hs12 : s1 < s2 := s_lt ha hab
  rw [div_lt_div_iff₀ hs1 hs2] at hrho
  have hβ0 : 0 < β := by linarith
  have hz1 : 0 < β * s1 := by positivity
  have hz2 : 0 ≤ β * s2 := by positivity
  have hββ : 0 < β * β := by positivity
  have key : β * s2 * A1 < β * s1 * A2 := by nlinarith
  constructor
  · have hc := chi_anti hz1 (by nlinarith : β * s1 ≤ β * s2)
    have h2 := mul_le_mul_of_nonneg_left h0 hz2
    have : β * s1 * psiR (β * s2) < β * s1 * (β * A2) := by
      have : β * s2 * (β * A1) < β * s1 * (β * A2) := by nlinarith
      linarith
    exact lt_of_mul_lt_mul_left this hz1.le
  · have hH := H_anti hσ1 hσ1le hz1 (by nlinarith : β * s1 ≤ β * s2)
    have hm := psiR_mono (mul_le_mul_of_nonneg_right hσm hz2)
    have hl1 : psiR (β * s1) - psiR (sig a * (β * s1)) ≤ A1 := by linarith
    have h2 := mul_le_mul_of_nonneg_left hl1 hz2
    have h3 : β * s1 * (psiR (β * s2) - psiR (sig b * (β * s2))) ≤
        β * s1 * (psiR (β * s2) - psiR (sig a * (β * s2))) :=
      mul_le_mul_of_nonneg_left (by linarith) hz1.le
    have : β * s1 * (psiR (β * s2) - psiR (sig b * (β * s2))) < β * s1 * A2 := by
      linarith
    have := lt_of_mul_lt_mul_left this hz1.le
    linarith

end OpRiskInspection.RandomVsPeriodic.EPS

open OpRiskInspection.RandomVsPeriodic OpRiskInspection.RandomVsPeriodic.EPS

theorem solution (β : ℝ) (hβ : 1 < β) :
    (∃ ε, 0 < ε ∧ costR β ε ≤ costD β ε) ∧
    ∀ ε₁ ε₂, 0 < ε₁ → ε₁ < ε₂ → costR β ε₁ ≤ costD β ε₁ → costR β ε₂ < costD β ε₂ := by
  refine ⟨⟨2, two_pos, (lt_of_U_pos hβ two_pos U_two).le⟩, ?_⟩
  intro a b ha hab h
  by_cases hU : 1 + b + b^2 < Real.exp b
  · exact lt_of_U_pos hβ (ha.trans hab) hU
  · have h' := le_min_iff.1 h
    obtain ⟨r0, r1⟩ := step hβ ha hab (not_lt.1 hU) h'.1 h'.2
    exact lt_min r0 r1
