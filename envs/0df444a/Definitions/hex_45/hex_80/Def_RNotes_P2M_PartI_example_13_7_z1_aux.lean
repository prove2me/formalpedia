-- Prove2me | Definitions.hex_45.hex_80.Def_RNotes_P2M_PartI_example_13_7_z1_aux
-- name    : RNotes_P2M_PartI_example_13_7_z1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:37:25.850601+00:00
-- url     : https://prove2.me/theorems/4580f6e5-46dd-5b49-bf4c-eb53881b9914
-- title:
--   Lost Notebook formalization support module P2M.PartI.example_13_7_z1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.example_13_7_z1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.example_13_7_z1_aux of the rnote repository at d8d674d3.

import Definitions.hex_00.hex_29.Def_RNotes_P2M_PartI_theorem_13_6_1
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

open Filter Set
open scoped BigOperators Topology

namespace RamanujanLostNotebook.PartI

noncomputable section

private def c137z (q : ℝ) : ℝ := ch13KInfRoot q 1

private def c137x (q : ℝ) : ℝ := -q ^ 2 * c137z q

private def c137x0 (q : ℝ) : ℝ := 1 - q + q ^ 2 - 2 * q ^ 3 + 4 * q ^ 4

private def c137D (q : ℝ) (y : ℝ) : ℝ :=
  (1 - q) * (1 - q ^ 2) - y * (1 - q ^ 2) + q ^ 2 * y ^ 2

private def c137m (q : ℝ) : ℝ :=
  16 * q ^ 5 - 16 * q ^ 4 + 12 * q ^ 3 - 12 * q ^ 2 + 17 * q - 8

private def c137a (q : ℝ) (n : ℕ) : ℝ :=
  k136A q n * q ^ (n * n + n) * (c137z q) ^ n

private lemma c137z_spec (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    -(q ^ 2)⁻¹ < c137z q ∧ c137z q < -q⁻¹ ∧ k136F q (c137z q) = 0 := by
  have h := theorem_13_6_1 q hq0 hq1 1 one_pos
  constructor
  · simpa [c137z] using h.1
  constructor
  · simpa [c137z] using h.2.1
  · have hc := k136F_cast q (c137z q)
    have h0 : (k136F q (c137z q) : ℂ) = 0 := by
      rw [hc]
      simpa [c137z] using h.2.2
    exact Complex.ofReal_eq_zero.mp h0

private lemma c137x_bounds (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    q < c137x q ∧ c137x q < 1 := by
  have hz := c137z_spec q hq0 hq1
  have hq2 : 0 < q ^ 2 := pow_pos hq0 2
  have hqne : q ≠ 0 := ne_of_gt hq0
  constructor
  · have h := mul_lt_mul_of_neg_left hz.2.1 (neg_neg_of_pos hq2)
    have heq : (-q ^ 2) * (-q⁻¹) = q := by
      rw [neg_mul_neg, pow_two, mul_assoc, mul_inv_cancel₀ hqne, mul_one]
    simp only [c137x]
    linarith
  · have h := mul_lt_mul_of_neg_left hz.1 (neg_neg_of_pos hq2)
    have heq : (-q ^ 2) * (-(q ^ 2)⁻¹) = 1 := by
      rw [neg_mul_neg, mul_inv_cancel₀ (pow_ne_zero 2 hqne)]
    simp only [c137x]
    linarith

private lemma c137z_split (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    k136F q (c137z q) = c137a q 0 + c137a q 1 + c137a q 2 +
      ∑' n : ℕ, c137a q (n + 3) := by
  have hs := k136F_term_summable q hq0 hq1 (c137z q)
  rw [k136F, (hs.sum_add_tsum_nat_add 3).symm]
  simp [c137a, Finset.sum_range_succ]

private lemma c137a_zero (q : ℝ) : c137a q 0 = 1 := by
  simp [c137a, k136A_zero]

private lemma c137a_one (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    c137a q 1 = -c137x q / (1 - q) := by
  have hqne : q ≠ 0 := ne_of_gt hq0
  have h1q : 1 - q ≠ 0 := by linarith
  have hA : k136A q 1 = (1 - q)⁻¹ := by simp [k136A, k136Poch]
  have hq2 : q ^ (1 * 1 + 1) = q ^ 2 := by norm_num
  simp only [c137a, c137x, hA, hq2, pow_one]
  field_simp

private lemma c137a_two (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    c137a q 2 = q ^ 2 * (c137x q) ^ 2 / ((1 - q) * (1 - q ^ 2)) := by
  have hqne : q ≠ 0 := ne_of_gt hq0
  have h1q : 1 - q ≠ 0 := by linarith
  have h1q2 : 1 - q ^ 2 ≠ 0 := by
    have hq1' : q < 1 := by linarith
    have : q ^ 2 < 1 := by nlinarith [sq_nonneg q]
    linarith
  have hA : k136A q 2 = ((1 - q) * (1 - q ^ 2))⁻¹ := by
    simp [k136A, k136Poch, Finset.prod_range_succ]
  have hq6 : q ^ (2 * 2 + 2) = q ^ 6 := by norm_num
  simp only [c137a, c137x, hA, hq6]
  field_simp

private lemma c137_term_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n : ℕ) :
    |c137a q (n + 3)| ≤ (64 / 27) * q ^ 6 * (1 / 3) ^ n := by
  have hq : q < 1 := by linarith
  have hqne : q ≠ 0 := ne_of_gt hq0
  have hx := c137x_bounds q hq0 hq1
  have hx0 : 0 ≤ c137x q := le_of_lt (lt_trans hq0 hx.1)
  have hx1 : c137x q ≤ 1 := le_of_lt hx.2
  have hzneg : c137z q < 0 := by
    have hz := c137z_spec q hq0 hq1
    have : 0 < q⁻¹ := inv_pos.mpr hq0
    linarith [hz.2.1]
  have hzabs : |c137z q| = c137x q / q ^ 2 := by
    rw [abs_of_neg hzneg]
    unfold c137x
    field_simp
  have h1 : |c137a q (n + 3)| =
      k136A q (n + 3) * q ^ ((n + 3) * (n + 3) + (n + 3)) * |c137z q| ^ (n + 3) := by
    rw [c137a, abs_mul, abs_mul, abs_of_pos (k136A_pos q hq0 hq1 (n + 3)),
      abs_of_pos (pow_pos hq0 _), abs_pow]
  have h2 : k136A q (n + 3) * q ^ ((n + 3) * (n + 3) + (n + 3)) * |c137z q| ^ (n + 3)
      = k136A q (n + 3) * q ^ ((n + 3) * (n + 2)) * (c137x q) ^ (n + 3) := by
    have hq2ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hqne
    rw [hzabs]
    have hexp : (n + 3) * (n + 3) + (n + 3) = (n + 3) * (n + 2) + 2 * (n + 3) := by ring
    rw [hexp, pow_add, pow_mul, div_pow]
    field_simp
    rw [pow_mul]
    ring
  have h3 : k136A q (n + 3) * q ^ ((n + 3) * (n + 2)) * (c137x q) ^ (n + 3)
      ≤ k136A q (n + 3) * q ^ (n + 6) := by
    have hxpow : (c137x q) ^ (n + 3) ≤ 1 := pow_le_one₀ hx0 hx1
    have hqpow : q ^ ((n + 3) * (n + 2)) ≤ q ^ (n + 6) :=
      pow_le_pow_of_le_one hq0.le hq.le (by nlinarith)
    calc
      k136A q (n + 3) * q ^ ((n + 3) * (n + 2)) * (c137x q) ^ (n + 3)
          = (k136A q (n + 3) * q ^ ((n + 3) * (n + 2))) * (c137x q) ^ (n + 3) := rfl
      _ ≤ (k136A q (n + 3) * q ^ ((n + 3) * (n + 2))) * 1 :=
          mul_le_mul_of_nonneg_left hxpow
            (mul_nonneg (k136A_pos q hq0 hq1 _).le (pow_nonneg hq0.le _))
      _ = k136A q (n + 3) * q ^ ((n + 3) * (n + 2)) := mul_one _
      _ ≤ k136A q (n + 3) * q ^ (n + 6) :=
          mul_le_mul_of_nonneg_left hqpow (k136A_pos q hq0 hq1 _).le
  have h4 : k136A q (n + 3) * q ^ (n + 6) ≤ (4 / 3) ^ (n + 3) * q ^ (n + 6) := by
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hq0.le _)
    calc
      k136A q (n + 3) ≤ ((1 - q)⁻¹) ^ (n + 3) := k136A_le_pow_inv q hq0 hq1 _
      _ ≤ (4 / 3) ^ (n + 3) := by
        apply pow_le_pow_left₀ (by positivity)
        rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1 - q)]
        linarith
  have h5 : (4 / 3) ^ (n + 3) * q ^ (n + 6) = (64 / 27) * q ^ 6 * (4 * q / 3) ^ n := by
    have h1 : ((4 : ℝ) / 3) ^ (n + 3) = (64 / 27) * ((4 : ℝ) / 3) ^ n := by
      rw [pow_add]
      ring
    have h2 : q ^ (n + 6) = q ^ 6 * q ^ n := by
      rw [pow_add]; ring
    have h3 : ((4 : ℝ) / 3) ^ n * q ^ n = (4 * q / 3) ^ n := by
      rw [← mul_pow]
      ring
    rw [h1, h2]
    calc
      (64 / 27 : ℝ) * (4 / 3) ^ n * (q ^ 6 * q ^ n)
          = (64 / 27) * q ^ 6 * ((4 / 3) ^ n * q ^ n) := by ring
      _ = (64 / 27) * q ^ 6 * (4 * q / 3) ^ n := by rw [h3]
  have h6 : (64 / 27) * q ^ 6 * (4 * q / 3) ^ n ≤ (64 / 27) * q ^ 6 * (1 / 3) ^ n := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    linarith
  calc
    |c137a q (n + 3)|
        = k136A q (n + 3) * q ^ ((n + 3) * (n + 3) + (n + 3)) * |c137z q| ^ (n + 3) := h1
    _ = k136A q (n + 3) * q ^ ((n + 3) * (n + 2)) * (c137x q) ^ (n + 3) := h2
    _ ≤ k136A q (n + 3) * q ^ (n + 6) := h3
    _ ≤ (4 / 3) ^ (n + 3) * q ^ (n + 6) := h4
    _ = (64 / 27) * q ^ 6 * (4 * q / 3) ^ n := h5
    _ ≤ (64 / 27) * q ^ 6 * (1 / 3) ^ n := h6

private lemma c137_tail_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    |∑' n : ℕ, c137a q (n + 3)| ≤ 4 * q ^ 6 := by
  have hg : HasSum (fun n : ℕ => (64 / 27) * q ^ 6 * (1 / 3) ^ n) ((32 / 9) * q ^ 6) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
      (by norm_num : (1 / 3 : ℝ) < 1)).mul_left ((64 / 27) * q ^ 6)
    have hval : ((64 / 27) * q ^ 6) * (1 - 1 / 3)⁻¹ = (32 / 9) * q ^ 6 := by
      norm_num
      ring
    rw [hval] at h
    exact h
  have h := tsum_of_norm_bounded hg (fun n => by
    rw [Real.norm_eq_abs]
    exact c137_term_bound q hq0 hq1 n)
  rw [Real.norm_eq_abs] at h
  have hle : (32 / 9) * q ^ 6 ≤ 4 * q ^ 6 := by
    nlinarith [pow_nonneg hq0.le 6]
  linarith

private lemma c137_equation (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    c137D q (c137x q) + (1 - q) * (1 - q ^ 2) * (∑' n : ℕ, c137a q (n + 3)) = 0 := by
  have hz := c137z_spec q hq0 hq1
  have hsplit := c137z_split q hq0 hq1
  have h0 := c137a_zero q
  have h1 := c137a_one q hq0 hq1
  have h2 := c137a_two q hq0 hq1
  have h : (0 : ℝ) = 1 - c137x q / (1 - q) +
      q ^ 2 * (c137x q) ^ 2 / ((1 - q) * (1 - q ^ 2)) +
      ∑' n : ℕ, c137a q (n + 3) := by
    rw [← hz.2.2, hsplit, h0, h1, h2]
    ring
  have h1q : 1 - q ≠ 0 := by linarith
  have h1q2 : 1 - q ^ 2 ≠ 0 := by
    have hq1' : q < 1 := by linarith
    have : q ^ 2 < 1 := by nlinarith [sq_nonneg q]
    linarith
  have hmul := congrArg (fun y => (1 - q) * (1 - q ^ 2) * y) h
  simp only [mul_zero] at hmul
  unfold c137D
  field_simp at hmul
  linarith [hmul]

private lemma c137_key (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    (c137x q - c137x0 q) * ((1 - q ^ 2) - q ^ 2 * (c137x q + c137x0 q))
      = q ^ 5 * c137m q + (1 - q) * (1 - q ^ 2) * (∑' n : ℕ, c137a q (n + 3)) := by
  have hE := c137_equation q hq0 hq1
  unfold c137D at hE
  unfold c137x0 c137m
  linear_combination (-1) * hE

private lemma c137_m_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    |c137m q| ≤ 9 := by
  have hq3 : q ^ 3 ≤ 1 / 64 := by
    have := pow_le_pow_left₀ hq0.le hq1.le 3
    norm_num at this ⊢
    exact this
  have hq4 : q ^ 4 ≤ 1 / 256 := by
    have := pow_le_pow_left₀ hq0.le hq1.le 4
    norm_num at this ⊢
    exact this
  have hq5 : q ^ 5 ≤ 1 / 1024 := by
    have := pow_le_pow_left₀ hq0.le hq1.le 5
    norm_num at this ⊢
    exact this
  have hlin : 0 ≤ 17 * q - 16 * q ^ 4 - 12 * q ^ 2 := by
    have hq2 : q ^ 2 ≤ 1 / 16 := by
      have := pow_le_pow_left₀ hq0.le hq1.le 2
      norm_num at this ⊢
      exact this
    have hbr : 0 ≤ 17 - 16 * q ^ 3 - 12 * q := by nlinarith
    nlinarith [mul_nonneg hq0.le hbr]
  rw [abs_le]
  constructor
  · unfold c137m
    nlinarith [hlin, pow_nonneg hq0.le 5, pow_nonneg hq0.le 3]
  · unfold c137m
    nlinarith [hq5, hq3, hq1, pow_nonneg hq0.le 4, pow_nonneg hq0.le 2]

private lemma c137_phi_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    3 / 4 ≤ (1 - q ^ 2) - q ^ 2 * (c137x q + c137x0 q) := by
  have hx := c137x_bounds q hq0 hq1
  have hx0le : c137x0 q ≤ 2 := by
    unfold c137x0
    have hq2 : q ^ 2 ≤ 1 / 16 := by
      have := pow_le_pow_left₀ hq0.le hq1.le 2
      norm_num at this ⊢
      exact this
    have hq4 : q ^ 4 ≤ 1 / 256 := by
      have := pow_le_pow_left₀ hq0.le hq1.le 4
      norm_num at this ⊢
      exact this
    nlinarith [pow_nonneg hq0.le 3]
  have hq2 : q ^ 2 ≤ 1 / 16 := by
    have := pow_le_pow_left₀ hq0.le hq1.le 2
    norm_num at this ⊢
    exact this
  have hxle : c137x q + c137x0 q ≤ 3 := by linarith [hx.2, hx0le]
  nlinarith [mul_le_mul_of_nonneg_left hxle (sq_nonneg q)]

private lemma c137_x_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    |c137x q - c137x0 q| ≤ 14 * q ^ 5 := by
  have hq : q < 1 := by linarith
  have hE := c137_key q hq0 hq1
  have hm := c137_m_bound q hq0 hq1
  have hphi := c137_phi_bound q hq0 hq1
  have hT := c137_tail_bound q hq0 hq1
  have hq5 : 0 ≤ q ^ 5 := pow_nonneg hq0.le 5
  have hphi_pos : 0 < (1 - q ^ 2) - q ^ 2 * (c137x q + c137x0 q) := by linarith
  have habs : |c137x q - c137x0 q| * ((1 - q ^ 2) - q ^ 2 * (c137x q + c137x0 q))
      = |q ^ 5 * c137m q + (1 - q) * (1 - q ^ 2) * (∑' n : ℕ, c137a q (n + 3))| := by
    rw [← abs_of_pos hphi_pos, ← abs_mul, hE]
  have hcoef : |(1 - q) * (1 - q ^ 2)| ≤ 1 := by
    have h1q : 0 < 1 - q := by linarith
    have h1q2 : 0 < 1 - q ^ 2 := by
      have : q ^ 2 < 1 := by nlinarith [sq_nonneg q]
      linarith
    rw [abs_of_pos (mul_pos h1q h1q2)]
    nlinarith [hq0, hq]
  have hT' : |(1 - q) * (1 - q ^ 2) * (∑' n : ℕ, c137a q (n + 3))| ≤ 4 * q ^ 6 := by
    rw [abs_mul]
    calc
      |(1 - q) * (1 - q ^ 2)| * |∑' n : ℕ, c137a q (n + 3)|
          ≤ 1 * (4 * q ^ 6) := mul_le_mul hcoef hT (abs_nonneg _) (by norm_num)
      _ = 4 * q ^ 6 := one_mul _
  have hRHS : |q ^ 5 * c137m q + (1 - q) * (1 - q ^ 2) * (∑' n : ℕ, c137a q (n + 3))|
      ≤ 10 * q ^ 5 := by
    calc
      |q ^ 5 * c137m q + (1 - q) * (1 - q ^ 2) * (∑' n : ℕ, c137a q (n + 3))|
          ≤ |q ^ 5 * c137m q| +
              |(1 - q) * (1 - q ^ 2) * (∑' n : ℕ, c137a q (n + 3))| := abs_add_le _ _
      _ = q ^ 5 * |c137m q| +
              |(1 - q) * (1 - q ^ 2) * (∑' n : ℕ, c137a q (n + 3))| := by
            rw [abs_mul, abs_of_nonneg hq5]
      _ ≤ q ^ 5 * 9 + 4 * q ^ 6 := by
            exact add_le_add (mul_le_mul_of_nonneg_left hm hq5) hT'
      _ ≤ 10 * q ^ 5 := by
            have hq6 : q ^ 6 ≤ q ^ 5 / 4 := by
              have h := mul_le_mul_of_nonneg_left hq1.le hq5
              rw [← pow_succ] at h
              simpa [div_eq_mul_inv] using h
            nlinarith
  have hmain : |c137x q - c137x0 q| * ((1 - q ^ 2) - q ^ 2 * (c137x q + c137x0 q))
      ≤ 10 * q ^ 5 := habs.le.trans hRHS
  have hthird : |c137x q - c137x0 q| * (3 / 4) ≤ 10 * q ^ 5 := by
    calc
      |c137x q - c137x0 q| * (3 / 4)
          ≤ |c137x q - c137x0 q| * ((1 - q ^ 2) - q ^ 2 * (c137x q + c137x0 q)) :=
            mul_le_mul_of_nonneg_left hphi (abs_nonneg _)
      _ ≤ 10 * q ^ 5 := hmain
  nlinarith

lemma c137_main :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => -q ^ 2 * ch13KInfRoot q 1 -
        ((1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 1 + (1 : ℝ) * q ^ 2 +
          (-2 : ℝ) * q ^ 3 + (4 : ℝ) * q ^ 4))
      (fun q : ℝ => q ^ 5) := by
  refine Asymptotics.IsBigO.of_bound 14 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with q hq
  have hB := c137_x_bound q hq.1 hq.2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hq.1 5)]
  have hpoly : (1 : ℝ) * q ^ 0 + (-1 : ℝ) * q ^ 1 + (1 : ℝ) * q ^ 2 +
      (-2 : ℝ) * q ^ 3 + (4 : ℝ) * q ^ 4 = c137x0 q := by
    unfold c137x0
    ring
  have hx : -q ^ 2 * ch13KInfRoot q 1 = c137x q := rfl
  rw [hx, hpoly]
  exact hB

end
end RamanujanLostNotebook.PartI


