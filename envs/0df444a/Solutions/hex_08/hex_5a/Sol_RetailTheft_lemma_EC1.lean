-- Prove2me | solution 1 for RetailTheft.lemma_EC1
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:13:44.961672+00:00
-- url     : https://prove2.me/submissions/80a01c2c-34dd-4e63-9611-82f37651ed8f

import Mathlib
import Definitions.hex_ec.hex_e2.Def_RetailTheft_Uniform

open RetailTheft

private lemma ec1_lam2_nonneg (b α θ : ℝ) (hb : 1 < b) (hα : 0 < α)
    (hθ : 0 ≤ θ) : 0 ≤ lam2 b α θ := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hb2 : 0 < b ^ 2 - 1 := by nlinarith
  unfold lam2
  refine mul_nonneg (div_nonneg (sub_nonneg.mpr ?_) (by positivity)) (by positivity)
  exact (Real.sqrt_le_left (by positivity)).mpr (sub_le_self _ (by positivity))

-- Multiply the zero equation by √R/d, absorbing the term 4Kxd² of R into N.
private lemma ec1_balance {B C K d x N R : ℝ} (hd : 0 < d) (hr : 0 < R)
    (hr' : R = C + 4 * K * x * d ^ 2)
    (hn : N + R = C - 2 * K * (2 + (1 - x) * d) * d)
    (hg : N / Real.sqrt R + B + Real.sqrt R = 0) :
    B * Real.sqrt (C / d ^ 2 + 4 * K * x) + C / d = 2 * K * (2 + (1 - x) * d) := by
  have hs : Real.sqrt (C / d ^ 2 + 4 * K * x) = Real.sqrt R / d := by
    have he : C / d ^ 2 + 4 * K * x = R / d ^ 2 := by
      rw [hr']
      field_simp
    rw [he, Real.sqrt_div hr.le, Real.sqrt_sq hd.le]
  rw [add_assoc, ← eq_neg_iff_add_eq_zero, div_eq_iff (Real.sqrt_pos.mpr hr).ne'] at hg
  rw [hs, ← mul_div_assoc, ← add_div, div_eq_iff hd.ne']
  linear_combination hg - hn - Real.sq_sqrt hr.le

theorem solution (b α θ : ℝ) (hb : 1 < b) (hα0 : 0 < α) (hα1 : α ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ1 : θ < 1) :
    {lam : ℝ | lam ∈ Set.Ioo (lam2 b α θ) (θ / (1 + θ)) ∧ g b α θ lam = 0}.Subsingleton := by
  let K := (b ^ 2 - 1) * α
  let C := b ^ 2 * (1 - α) ^ 2 + 4 * α
  let d := fun x : ℝ => θ / x - (1 + θ)
  let I := Set.Ioo (lam2 b α θ) (θ / (1 + θ))
  have hb0 : 0 < b := by linarith
  have hK : 0 < K := mul_pos (by nlinarith) hα0
  have hC : 0 < C := add_pos_of_nonneg_of_pos
    (mul_nonneg (sq_nonneg b) (pow_nonneg (sub_nonneg.mpr hα1) 2)) (by positivity)
  have ht : 0 < 1 + θ := by positivity
  have hx0 {x : ℝ} (hx : x ∈ I) : 0 < x :=
    (ec1_lam2_nonneg b α θ hb hα0 hθ0).trans_lt hx.1
  have hd {x : ℝ} (hx : x ∈ I) : 0 < d x := by
    apply sub_pos.mpr
    rw [lt_div_iff₀ (hx0 hx), mul_comm]
    exact (lt_div_iff₀ ht).mp hx.2
  let F := fun x : ℝ =>
    b * (1 + α) * Real.sqrt (C / (d x) ^ 2 + 4 * K * x) + C / d x -
      2 * K * (2 + (1 - x) * d x)
  have hzero (x : ℝ) (hx : x ∈ I) (hg : g b α θ x = 0) : F x = 0 := by
    have hx' := hx0 hx
    have hr : rad3 b α θ x = C + 4 * K * x * (d x) ^ 2 := by
      dsimp [rad3, C, K, d]
      field_simp
      ring
    have hr0 : 0 < rad3 b α θ x := by rw [hr]; positivity
    unfold g at hg
    apply sub_eq_zero.mpr
    refine ec1_balance (hd hx) hr0 hr ?_ hg
    dsimp [rad3, C, K, d]
    field_simp
    ring
  have hmono : StrictMonoOn F I := by
    intro x hx y hy hxy
    have hx' := hx0 hx
    have hdx := hd hx
    have hdy := hd hy
    have hθ : 0 < θ := (mul_pos hx' ht).trans ((lt_div_iff₀ ht).mp hx.2)
    have hdyx : d y < d x := sub_lt_sub_right (div_lt_div_of_pos_left hθ hx' hxy) _
    have hx1 : x < 1 :=
      hx.2.trans ((div_le_self hθ0 (le_add_of_nonneg_right hθ0)).trans_lt hθ1)
    refine sub_lt_sub (add_lt_add ?_ (div_lt_div_of_pos_left hC hdy hdyx)) ?_
    · refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by positivity) ?_) (by positivity)
      exact add_lt_add
        (div_lt_div_of_pos_left hC (by positivity) ((sq_lt_sq₀ hdy.le hdx.le).mpr hdyx))
        (mul_lt_mul_of_pos_left hxy (by positivity))
    · refine mul_lt_mul_of_pos_left (add_lt_add_of_le_of_lt le_rfl ?_) (by positivity)
      exact mul_lt_mul (sub_lt_sub_left hxy 1) hdyx.le hdy (sub_nonneg.mpr hx1.le)
  rintro x ⟨hx, hgx⟩ y ⟨hy, hgy⟩
  exact hmono.injOn hx hy ((hzero x hx hgx).trans (hzero y hy hgy).symm)
