-- Prove2me | solution 1 for LL_BinetKernel1127.binet_kernel_abs_le
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-27T18:33:19.798047+00:00
-- url     : https://prove2.me/submissions/3490eece-675c-421b-a89e-f11169ea8e3d

import Mathlib

open Complex MeasureTheory Set

namespace Sol_LL_BinetKernel1127

noncomputable section

def A1 (y : ℝ) : ℝ := 1 - y / 2 + y ^ 2 / 12
def A2 (y : ℝ) : ℝ := 1 + y / 2 + y ^ 2 / 12
def B1 (y : ℝ) : ℝ := 1 - y / 2 + y ^ 2 / 12 - y ^ 4 / 720
def B2 (y : ℝ) : ℝ := 1 + y / 2 + y ^ 2 / 12 - y ^ 4 / 720

lemma A1_pos (y : ℝ) : 0 < A1 y := by unfold A1; nlinarith [sq_nonneg (y - 3)]
lemma A2_pos (y : ℝ) : 0 < A2 y := by unfold A2; nlinarith [sq_nonneg (y + 3)]

lemma hd_A1 (y : ℝ) : HasDerivAt A1 (-1 / 2 + y / 6) y := by
  have h := (((hasDerivAt_id' y).div_const 2).const_sub 1).fun_add ((hasDerivAt_pow 2 y).div_const 12)
  exact h.congr_deriv (by norm_num <;> ring)

lemma hd_A2 (y : ℝ) : HasDerivAt A2 (1 / 2 + y / 6) y := by
  have h := (((hasDerivAt_id' y).div_const 2).const_add 1).fun_add ((hasDerivAt_pow 2 y).div_const 12)
  exact h.congr_deriv (by norm_num <;> ring)

lemma hd_B1 (y : ℝ) : HasDerivAt B1 (-1 / 2 + y / 6 - y ^ 3 / 180) y := by
  have h := ((((hasDerivAt_id' y).div_const 2).const_sub 1).fun_add
    ((hasDerivAt_pow 2 y).div_const 12)).fun_sub ((hasDerivAt_pow 4 y).div_const 720)
  exact h.congr_deriv (by norm_num <;> ring)

lemma hd_B2 (y : ℝ) : HasDerivAt B2 (1 / 2 + y / 6 - y ^ 3 / 180) y := by
  have h := ((((hasDerivAt_id' y).div_const 2).const_add 1).fun_add
    ((hasDerivAt_pow 2 y).div_const 12)).fun_sub ((hasDerivAt_pow 4 y).div_const 720)
  exact h.congr_deriv (by norm_num <;> ring)

/-- Padé upper bound: `A2 x ≤ e^x A1 x` for `x ≥ 0`. -/
lemma upper_key {x : ℝ} (hx : 0 ≤ x) : A2 x ≤ Real.exp x * A1 x := by
  set G : ℝ → ℝ := fun y => y + Real.log (A1 y) - Real.log (A2 y) with hG
  set G' : ℝ → ℝ := fun y => 1 + (-1 / 2 + y / 6) / A1 y - (1 / 2 + y / 6) / A2 y with hG'
  have hder : ∀ y, HasDerivAt G (G' y) y := fun y =>
    ((hasDerivAt_id' y).fun_add ((hd_A1 y).log (A1_pos y).ne')).fun_sub
      ((hd_A2 y).log (A2_pos y).ne')
  have hnn : 0 ≤ G' := by
    intro y
    have h1 := A1_pos y
    have h2 := A2_pos y
    have h1' := h1.ne'
    have h2' := h2.ne'
    have key : G' y * (A1 y * A2 y) = y ^ 4 / 144 := by
      simp only [hG']
      field_simp
      unfold A1 A2
      ring
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg (mul_pos h1 h2)
    have : 0 ≤ y ^ 4 / 144 := by positivity
    simp only [Pi.zero_apply] at *
    linarith
  have hmono := monotone_of_hasDerivAt_nonneg hder hnn
  have h0 : G 0 = 0 := by simp [hG, A1, A2]
  have hGx : 0 ≤ G x := h0 ▸ hmono hx
  simp only [hG] at hGx
  have hl : Real.log (A2 x) ≤ Real.log (Real.exp x * A1 x) := by
    rw [Real.log_mul (Real.exp_pos x).ne' (A1_pos x).ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff (A2_pos x) (mul_pos (Real.exp_pos x) (A1_pos x))).1 hl

lemma B2_pos {y : ℝ} (hy0 : 0 ≤ y) (hy4 : y ≤ 4) : 0 < B2 y := by
  unfold B2
  have : y ^ 4 ≤ 4 ^ 4 := pow_le_pow_left₀ hy0 hy4 4
  nlinarith [sq_nonneg y]

lemma B1_pos_of_le {x y : ℝ} (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx : 0 < B1 x) : 0 < B1 y := by
  have hs : 0 ≤ x + y := by linarith
  have hQ : 0 ≤ 1 / 2 - (x + y) / 12 + (x + y) * (x ^ 2 + y ^ 2) / 720 := by
    nlinarith [mul_nonneg hs (sq_nonneg (x + y - 6)), sq_nonneg (x + y - 13 / 2),
      mul_nonneg hs (sq_nonneg (x - y))]
  have e : B1 y = B1 x + (x - y) * (1 / 2 - (x + y) / 12 + (x + y) * (x ^ 2 + y ^ 2) / 720) := by
    unfold B1; ring
  rw [e]
  nlinarith [mul_nonneg (sub_nonneg.2 hyx) hQ]

/-- Lower bound: `e^x B1 x ≤ B2 x` for `0 ≤ x ≤ 4`. -/
lemma lower_key {x : ℝ} (hx0 : 0 ≤ x) (hx4 : x ≤ 4) : Real.exp x * B1 x ≤ B2 x := by
  rcases le_or_gt (B1 x) 0 with hb | hb
  · have := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos x).le hb
    linarith [B2_pos hx0 hx4]
  set ψ : ℝ → ℝ := fun y => Real.log (B2 y) - Real.log (B1 y) - y with hψ
  set ψ' : ℝ → ℝ := fun y =>
    (1 / 2 + y / 6 - y ^ 3 / 180) / B2 y - (-1 / 2 + y / 6 - y ^ 3 / 180) / B1 y - 1 with hψ'
  have hpos : ∀ y ∈ Icc 0 x, 0 < B1 y ∧ 0 < B2 y := fun y hy =>
    ⟨B1_pos_of_le hy.1 hy.2 hb, B2_pos hy.1 (hy.2.trans hx4)⟩
  have hder : ∀ y ∈ Icc 0 x, HasDerivAt ψ (ψ' y) y := fun y hy =>
    (((hd_B2 y).log (hpos y hy).2.ne').fun_sub ((hd_B1 y).log (hpos y hy).1.ne')).fun_sub
      (hasDerivAt_id' y)
  have hcont : ContinuousOn ψ (Icc 0 x) := fun y hy => (hder y hy).continuousAt.continuousWithinAt
  have hint : interior (Icc (0 : ℝ) x) ⊆ Icc 0 x := interior_subset
  have hmono : MonotoneOn ψ (Icc 0 x) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hcont
      (fun y hy => (hder y (hint hy)).hasDerivWithinAt) (fun y hy => ?_)
    have hy := hint hy
    obtain ⟨h1, h2⟩ := hpos y hy
    have h1' := h1.ne'
    have h2' := h2.ne'
    have key : ψ' y * (B1 y * B2 y) = y ^ 6 * (120 - y ^ 2) / 518400 := by
      simp only [hψ']
      field_simp
      unfold B1 B2
      ring
    have hy4 : y ≤ 4 := hy.2.trans hx4
    have hy2 : y ^ 2 ≤ 16 := by nlinarith [hy.1]
    have : 0 ≤ y ^ 6 * (120 - y ^ 2) / 518400 := by
      apply div_nonneg _ (by norm_num)
      exact mul_nonneg (by positivity) (by linarith)
    by_contra hneg
    push_neg at hneg
    have := mul_neg_of_neg_of_pos hneg (mul_pos h1 h2)
    linarith
  have h0 : ψ 0 = 0 := by simp [hψ, B1, B2]
  have hψx : 0 ≤ ψ x := h0 ▸ hmono ⟨le_refl 0, hx0⟩ ⟨hx0, le_refl x⟩ hx0
  simp only [hψ] at hψx
  have hl : Real.log (Real.exp x * B1 x) ≤ Real.log (B2 x) := by
    rw [Real.log_mul (Real.exp_pos x).ne' hb.ne', Real.log_exp]
    linarith
  exact (Real.log_le_log_iff (mul_pos (Real.exp_pos x) hb) (B2_pos hx0 hx4)).1 hl

theorem binet_kernel_abs_le (x : ℝ) (hx : 0 < x) :
    |1 / (Real.exp x - 1) - 1 / x + 1 / 2 - x / 12| ≤ x ^ 3 / 720 := by
  set u := Real.exp x with hu_def
  have hu : 1 < u := by have := Real.add_one_lt_exp hx.ne'; linarith
  have hu1 : u - 1 ≠ 0 := by linarith
  have hx' : x ≠ 0 := hx.ne'
  have hD : 0 < x * (u - 1) := mul_pos hx (by linarith)
  set E := 1 / (u - 1) - 1 / x + 1 / 2 - x / 12 with hE
  have eU : E * (x * (u - 1)) = A2 x - u * A1 x := by
    simp only [hE]; field_simp; unfold A1 A2; ring
  have eL : (E + x ^ 3 / 720) * (x * (u - 1)) = B2 x - u * B1 x := by
    simp only [hE]; field_simp; unfold B1 B2; ring
  have hup : E ≤ 0 := by
    have := upper_key hx.le
    by_contra h
    push_neg at h
    have := mul_pos h hD
    linarith
  have hlow : -(x ^ 3 / 720) ≤ E := by
    rcases le_or_gt x 4 with hx4 | hx4
    · have := lower_key hx.le hx4
      by_contra h
      push_neg at h
      have h' : E + x ^ 3 / 720 < 0 := by linarith
      have := mul_neg_of_neg_of_pos h' hD
      linarith
    · have hinv : 0 < 1 / (u - 1) := by apply div_pos one_pos; linarith
      have hpoly : 0 ≤ -(1 / x) + 1 / 2 - x / 12 + x ^ 3 / 720 := by
        have e : -(1 / x) + 1 / 2 - x / 12 + x ^ 3 / 720 =
            (x ^ 4 - 60 * x ^ 2 + 360 * x - 720) / (720 * x) := by
          field_simp; ring
        rw [e]
        apply div_nonneg _ (by positivity)
        have ht : 0 ≤ x - 4 := by linarith
        nlinarith [pow_nonneg ht 2, pow_nonneg ht 3, pow_nonneg ht 4]
      simp only [hE]
      linarith
  rw [abs_le]
  constructor
  · exact hlow
  · have : 0 ≤ x ^ 3 / 720 := by positivity
    linarith

end

end Sol_LL_BinetKernel1127

theorem solution (x : ℝ) (hx : 0 < x) :
    |1 / (Real.exp x - 1) - 1 / x + 1 / 2 - x / 12| ≤ x ^ 3 / 720 := Sol_LL_BinetKernel1127.binet_kernel_abs_le x hx
