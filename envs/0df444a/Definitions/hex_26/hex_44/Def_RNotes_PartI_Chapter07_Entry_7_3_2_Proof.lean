-- Prove2me | Definitions.hex_26.hex_44.Def_RNotes_PartI_Chapter07_Entry_7_3_2_Proof
-- name    : RNotes_PartI_Chapter07_Entry_7_3_2_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:43:32.299716+00:00
-- url     : https://prove2.me/theorems/2644ead6-1d63-5861-a2fa-081db816bbdd
-- title:
--   Lost Notebook formalization support module PartI.Chapter07.Entry_7_3_2_Proof
-- statement:
--   Support module `RNotes.PartI.Chapter07.Entry_7_3_2_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter07.Entry_7_3_2_Proof of the rnote repository at 70aab5fc.

import Definitions.hex_be.hex_b2.Def_RNotes_PartI_Chapter07_Entry_7_3_2
import Mathlib.NumberTheory.ZetaValues

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter07.Entry_7_3_2_Proof

open RNotes.PartI.Chapter07.Entry_7_3_2
open Nat Finset

/-- The primitive character mod 4 equals sin(pi*n/2) for natural n. -/
private lemma chi4_eq_sin (n : ℕ) :
    chi4 n = Real.sin (Real.pi * (n : ℝ) / 2) := by
  have h : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases h with (h | h | h | h)
  · -- n % 4 = 0
    have h1 : Even n := by
      rw [even_iff_exists_two_mul]
      use n / 2
      omega
    simp [chi4, h1]
    have h2 : ∃ k : ℕ, n = 4 * k := by
      use n / 4
      omega
    rcases h2 with ⟨k, rfl⟩
    have hsin : Real.sin (Real.pi * (↑(4 * k) : ℝ) / 2) = 0 := by
      have h : Real.pi * (↑(4 * k) : ℝ) / 2 = (↑(2 * k) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [h]
      exact Real.sin_nat_mul_pi (2 * k)
    simpa using hsin.symm
  · -- n % 4 = 1
    have h1 : ¬Even n := by
      rw [even_iff_exists_two_mul]
      rintro ⟨m, hm⟩
      omega
    simp [chi4, h1, h]
    have h2 : ∃ k : ℕ, n = 4 * k + 1 := by
      use n / 4
      omega
    rcases h2 with ⟨k, rfl⟩
    have hsin : Real.sin (Real.pi * (↑(4 * k + 1) : ℝ) / 2) = 1 := by
      have h : Real.pi * (↑(4 * k + 1) : ℝ) / 2 = Real.pi / 2 + (↑k : ℤ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [h]
      rw [Real.sin_add_int_mul_two_pi]
      simp [Real.sin_pi_div_two]
    simpa using hsin.symm
  · -- n % 4 = 2
    have h1 : Even n := by
      rw [even_iff_exists_two_mul]
      use n / 2
      omega
    simp [chi4, h1]
    have h2 : ∃ k : ℕ, n = 4 * k + 2 := by
      use n / 4
      omega
    rcases h2 with ⟨k, rfl⟩
    have hsin : Real.sin (Real.pi * (↑(4 * k + 2) : ℝ) / 2) = 0 := by
      have h : Real.pi * (↑(4 * k + 2) : ℝ) / 2 = (↑(2 * k + 1) : ℝ) * Real.pi := by
        push_cast
        ring
      rw [h]
      exact Real.sin_nat_mul_pi (2 * k + 1)
    simpa using hsin.symm
  · -- n % 4 = 3
    have h1 : ¬Even n := by
      rw [even_iff_exists_two_mul]
      rintro ⟨m, hm⟩
      omega
    simp [chi4, h1, h]
    have h2 : ∃ k : ℕ, n = 4 * k + 3 := by
      use n / 4
      omega
    rcases h2 with ⟨k, rfl⟩
    have hsin : Real.sin (Real.pi * (↑(4 * k + 3) : ℝ) / 2) = -1 := by
      have h : Real.pi * (↑(4 * k + 3) : ℝ) / 2 = 3 * Real.pi / 2 + (↑k : ℤ) * (2 * Real.pi) := by
        push_cast
        ring
      rw [h]
      rw [Real.sin_add_int_mul_two_pi]
      rw [show (3 : ℝ) * Real.pi / 2 = Real.pi + Real.pi / 2 by ring]
      simp [Real.sin_add, Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
      <;> norm_num
    simpa using hsin.symm


private lemma zetaAt_two :
    zetaAt 2 = Real.pi ^ 2 / 6 := by
  calc
    zetaAt 2 = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
      unfold zetaAt
      apply tsum_congr
      intro n
      by_cases hn : n = 0 <;> simp [hn]
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq


private lemma zetaAt_four :
    zetaAt 4 = Real.pi ^ 4 / 90 := by
  calc
    zetaAt 4 = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 4 := by
      unfold zetaAt
      apply tsum_congr
      intro n
      by_cases hn : n = 0 <;> simp [hn]
    _ = Real.pi ^ 4 / 90 := hasSum_zeta_four.tsum_eq


private lemma zetaAt_six :
    zetaAt 6 = Real.pi ^ 6 / 945 := by
  unfold zetaAt
  have hsum :
      (∑' (b : ℕ), 1 / (b : ℝ) ^ (2 * 3)) =
        (-1 : ℝ)^(3+1) * 2^(2*3-1) * Real.pi^(2*3) * (_root_.bernoulli 6) / Nat.factorial 6 := by
    have h := hasSum_zeta_nat (k := 3) (by decide : (3 : ℕ) ≠ 0)
    exact h.tsum_eq

  have hzero :
      (∑' (n : ℕ), if n = 0 then 0 else 1 / (n : ℝ)^6) =
        ∑' (n : ℕ), 1 / (n : ℝ) ^ (2 * 3) := by
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · subst hn
      simp
    · simp [hn]

  rw [hzero, hsum]
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by decide : 6 ≠ 1)]
  have hB6 : _root_.bernoulli' 6 = 1 / 42 := by
    rw [_root_.bernoulli'_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [_root_.bernoulli'_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5)]
    have h62 : Nat.choose 6 2 = 15 := by decide
    have h64 : Nat.choose 6 4 = 15 := by decide
    rw [h62, h64]
    norm_num
  rw [hB6]
  norm_num
  ring


private lemma beta_three :
    (∑' n : ℕ,
      if n = 0 then 0 else chi4 n / (n : ℝ) ^ 3) =
      Real.pi ^ 3 / 32 := by
  calc
    (∑' n : ℕ,
      if n = 0 then 0 else chi4 n / (n : ℝ) ^ 3) =
        ∑' n : ℕ,
          (1 : ℝ) / (n : ℝ) ^ 3 * Real.sin (Real.pi * n / 2) := by
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · simp [hn]
      · rw [if_neg hn, chi4_eq_sin]
        ring
    _ = Real.pi ^ 3 / 32 := hasSum_L_function_mod_four_eval_three.tsum_eq


private lemma bernoulli5_quarter :
    (Polynomial.bernoulli 5).eval (1 / 4 : ℚ) = -25 / 1024 := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ,
    Polynomial.eval_add, Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add]
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two]
  rw [_root_.bernoulli_eq_zero_of_odd
      (by decide : Odd 3) (by decide : 1 < 3)]
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1),
      _root_.bernoulli'_four]
  rw [_root_.bernoulli_eq_zero_of_odd
      (by decide : Odd 5) (by decide : 1 < 5)]
  norm_num [Nat.choose]


private lemma bernoulli7_quarter :
    (Polynomial.bernoulli 7).eval (1 / 4 : ℚ) = 427 / 16384 := by
  have hB5p : _root_.bernoulli' 5 = 0 :=
    _root_.bernoulli'_eq_zero_of_odd
      (by decide : Odd 5) (by decide : 1 < 5)
  have hB6p : _root_.bernoulli' 6 = 1 / 42 := by
    rw [_root_.bernoulli'_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [_root_.bernoulli'_eq_zero_of_odd (by decide : Odd 5) (by decide : 1 < 5)]
    have h62 : Nat.choose 6 2 = 15 := by decide
    have h64 : Nat.choose 6 4 = 15 := by decide
    rw [h62, h64]
    norm_num
  have hB6 : _root_.bernoulli 6 = 1 / 42 := by
    rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by decide : 6 ≠ 1), hB6p]
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ,
    Polynomial.eval_add, Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add]
  rw [_root_.bernoulli_zero, _root_.bernoulli_one, _root_.bernoulli_two]
  rw [_root_.bernoulli_eq_zero_of_odd
      (by decide : Odd 3) (by decide : 1 < 3)]
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one (by decide : 4 ≠ 1),
      _root_.bernoulli'_four]
  rw [_root_.bernoulli_eq_zero_of_odd
      (by decide : Odd 5) (by decide : 1 < 5)]
  rw [hB6]
  rw [_root_.bernoulli_eq_zero_of_odd
      (by decide : Odd 7) (by decide : 1 < 7)]
  norm_num [Nat.choose]


private lemma beta_five :
    (∑' n : ℕ,
      if n = 0 then 0 else chi4 n / (n : ℝ) ^ 5) =
      5 * Real.pi ^ 5 / 1536 := by
  have hsin :
      HasSum
        (fun n : ℕ =>
          (1 : ℝ) / (n : ℝ) ^ 5 * Real.sin (Real.pi * n / 2))
        (5 * Real.pi ^ 5 / 1536) := by
    apply (congr_arg₂ HasSum ?_ ?_).to_iff.mp <|
      hasSum_one_div_nat_pow_mul_sin (k := 2) (by norm_num)
        (show (1 / 4 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    · ext n
      ring_nf
    · have hx :
          (1 / 4 : ℝ) = (algebraMap ℚ ℝ) (1 / 4 : ℚ) := by
        norm_num
      rw [hx, mul_pow, Polynomial.eval_map, Polynomial.eval₂_at_apply,
        (by decide : 2 * 2 + 1 = 5)]
      rw [bernoulli5_quarter]
      norm_num [Nat.factorial]
      ring
  calc
    (∑' n : ℕ,
      if n = 0 then 0 else chi4 n / (n : ℝ) ^ 5) =
        ∑' n : ℕ,
          (1 : ℝ) / (n : ℝ) ^ 5 * Real.sin (Real.pi * n / 2) := by
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · simp [hn]
      · rw [if_neg hn, chi4_eq_sin]
        ring
    _ = 5 * Real.pi ^ 5 / 1536 := hsin.tsum_eq


private lemma beta_seven :
    (∑' n : ℕ,
      if n = 0 then 0 else chi4 n / (n : ℝ) ^ 7) =
      61 * Real.pi ^ 7 / 184320 := by
  have hsin :
      HasSum
        (fun n : ℕ =>
          (1 : ℝ) / (n : ℝ) ^ 7 * Real.sin (Real.pi * n / 2))
        (61 * Real.pi ^ 7 / 184320) := by
    apply (congr_arg₂ HasSum ?_ ?_).to_iff.mp <|
      hasSum_one_div_nat_pow_mul_sin (k := 3) (by norm_num)
        (show (1 / 4 : ℝ) ∈ Set.Icc 0 1 by norm_num)
    · ext n
      ring_nf
    · have hx :
          (1 / 4 : ℝ) = (algebraMap ℚ ℝ) (1 / 4 : ℚ) := by
        norm_num
      rw [hx, mul_pow, Polynomial.eval_map, Polynomial.eval₂_at_apply,
        (by decide : 2 * 3 + 1 = 7)]
      rw [bernoulli7_quarter]
      norm_num [Nat.factorial]
      ring
  calc
    (∑' n : ℕ,
      if n = 0 then 0 else chi4 n / (n : ℝ) ^ 7) =
        ∑' n : ℕ,
          (1 : ℝ) / (n : ℝ) ^ 7 * Real.sin (Real.pi * n / 2) := by
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · simp [hn]
      · rw [if_neg hn, chi4_eq_sin]
        ring
    _ = 61 * Real.pi ^ 7 / 184320 := hsin.tsum_eq


/-- The first explicit coefficient in (7.3.12). -/
theorem coefficient_two : coefficient 2 = 1 / 48 := by
  have hG : Real.Gamma (2 : ℕ) = 1 := by
    norm_num [Real.Gamma_nat_eq_factorial]
  unfold coefficient
  rw [hG, zetaAt_two, beta_three]
  field_simp [Real.pi_ne_zero]
  ring


/-- The second explicit coefficient in (7.3.12). -/
theorem coefficient_four : coefficient 4 = 1 / 1152 := by
  have hG : Real.Gamma (4 : ℕ) = 6 := by
    norm_num [Real.Gamma_nat_eq_factorial]
  unfold coefficient
  rw [hG, zetaAt_four, beta_five]
  field_simp [Real.pi_ne_zero]
  ring


/-- The third explicit coefficient in (7.3.12). -/
theorem coefficient_six : coefficient 6 = 61 / 362880 := by
  have hG : Real.Gamma (6 : ℕ) = 120 := by
    norm_num [Real.Gamma_nat_eq_factorial]
  unfold coefficient
  rw [hG, zetaAt_six, beta_seven]
  field_simp [Real.pi_ne_zero]
  ring

end RNotes.PartI.Chapter07.Entry_7_3_2_Proof


