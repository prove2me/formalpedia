-- Prove2me | Definitions.hex_35.hex_4a.Def_RNotes_PartI_Chapter07_Entry_7_3_1_Coefficients
-- name    : RNotes_PartI_Chapter07_Entry_7_3_1_Coefficients
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:43:09.581606+00:00
-- url     : https://prove2.me/theorems/354a2993-c800-5786-b4a3-12a79aa7ae78
-- title:
--   Lost Notebook formalization support module PartI.Chapter07.Entry_7_3_1_Coefficients
-- statement:
--   Support module `RNotes.PartI.Chapter07.Entry_7_3_1_Coefficients` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter07.Entry_7_3_1_Coefficients of the rnote repository at 70aab5fc.

import Definitions.hex_53.hex_3c.Def_RNotes_PartI_Chapter07_Entry_7_3_1
import Mathlib.NumberTheory.ZetaValues

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 7.3.1: Coefficient evaluations

This file proves the three coefficient values from (7.3.8):
- coefficient 2 = 1/108
- coefficient 4 = 1/4320
- coefficient 6 = 1/38880

The proof follows the same pattern as Entry_7_3_2_Proof.lean, using
hasSum_one_div_nat_pow_mul_sin and Bernoulli polynomial evaluations.
-/

namespace RNotes.PartI.Chapter07.Entry_7_3_1_Coefficients

open RNotes.PartI.Chapter07.Entry_7_3_1
open Nat Finset

/-! ## Character modulo 3 -/

/-- The mod-3 character defined directly. -/
private def chi3 (n : ℕ) : ℝ :=
  if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1

/-- The mod-3 character equals (2/√3) sin(2πn/3). -/
private lemma chi3_eq_sin (n : ℕ) :
    chi3 n =
      (2 / Real.sqrt 3) *
        Real.sin (2 * Real.pi * (n : ℝ) / 3) := by
  simp [chi3]
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have h : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h with h0 | h1 | h2
  · rw [if_pos h0]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 3 * k := by
      exact ⟨n / 3, by omega⟩
    have harg :
        2 * Real.pi * (↑(3 * k) : ℝ) / 3 =
          0 + (↑k : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.sin_add_int_mul_two_pi]
    simp
  · have h0 : n % 3 ≠ 0 := by omega
    rw [if_neg h0, if_pos h1]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 3 * k + 1 := by
      exact ⟨n / 3, by omega⟩
    have harg :
        2 * Real.pi * (↑(3 * k + 1) : ℝ) / 3 =
          2 * Real.pi / 3 + (↑k : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.sin_add_int_mul_two_pi]
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    field_simp [hsqrt]
  · have h0 : n % 3 ≠ 0 := by omega
    have h1 : n % 3 ≠ 1 := by omega
    rw [if_neg h0, if_neg h1]
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = 3 * k + 2 := by
      exact ⟨n / 3, by omega⟩
    have harg :
        2 * Real.pi * (↑(3 * k + 2) : ℝ) / 3 =
          4 * Real.pi / 3 + (↑k : ℤ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [harg, Real.sin_add_int_mul_two_pi]
    rw [show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring,
      Real.sin_add]
    simp [Real.sin_pi_div_three, hsqrt]

/-! ## Zeta values -/

/-- ζ(2) = π²/6. -/
private lemma zetaAt_two :
    zetaAt 2 = Real.pi ^ 2 / 6 := by
  calc
    zetaAt 2 = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
      unfold zetaAt
      apply tsum_congr
      intro n
      by_cases hn : n = 0 <;> simp [hn]
    _ = Real.pi ^ 2 / 6 := hasSum_zeta_two.tsum_eq

/-- ζ(4) = π⁴/90. -/
private lemma zetaAt_four :
    zetaAt 4 = Real.pi ^ 4 / 90 := by
  calc
    zetaAt 4 = ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 4 := by
      unfold zetaAt
      apply tsum_congr
      intro n
      by_cases hn : n = 0 <;> simp [hn]
    _ = Real.pi ^ 4 / 90 := hasSum_zeta_four.tsum_eq

/-- ζ(6) = π⁶/945. -/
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

/-! ## Bernoulli polynomial evaluations at 1/3 -/

/-- B₃(1/3) = 1/27. -/
private lemma bernoulli3_third :
    (Polynomial.bernoulli 3).eval (1 / 3 : ℚ) = 1 / 27 := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ,
    Polynomial.eval_add, Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add]
  rw [_root_.bernoulli_zero, _root_.bernoulli_one,
    _root_.bernoulli_two]
  rw [_root_.bernoulli_eq_zero_of_odd
    (by decide : Odd 3) (by decide : 1 < 3)]
  norm_num [Nat.choose]

/-- B₅(1/3) = -5/243. -/
private lemma bernoulli5_third :
    (Polynomial.bernoulli 5).eval (1 / 3 : ℚ) = -5 / 243 := by
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ,
    Polynomial.eval_add, Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add]
  rw [_root_.bernoulli_zero, _root_.bernoulli_one,
    _root_.bernoulli_two]
  rw [_root_.bernoulli_eq_zero_of_odd
    (by decide : Odd 3) (by decide : 1 < 3)]
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one
      (by decide : 4 ≠ 1),
    _root_.bernoulli'_four]
  rw [_root_.bernoulli_eq_zero_of_odd
    (by decide : Odd 5) (by decide : 1 < 5)]
  norm_num [Nat.choose]

/-- B₇(1/3) = 49/2187. -/
private lemma bernoulli7_third :
    (Polynomial.bernoulli 7).eval (1 / 3 : ℚ) = 49 / 2187 := by
  have hB6p : _root_.bernoulli' 6 = 1 / 42 := by
    rw [_root_.bernoulli'_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [_root_.bernoulli'_eq_zero_of_odd
      (by decide : Odd 5) (by decide : 1 < 5)]
    have h62 : Nat.choose 6 2 = 15 := by decide
    have h64 : Nat.choose 6 4 = 15 := by decide
    rw [h62, h64]
    norm_num
  have hB6 : _root_.bernoulli 6 = 1 / 42 := by
    rw [_root_.bernoulli_eq_bernoulli'_of_ne_one
      (by decide : 6 ≠ 1), hB6p]
  simp_rw [Polynomial.bernoulli, Finset.sum_range_succ,
    Polynomial.eval_add, Polynomial.eval_monomial]
  rw [Finset.sum_range_zero, Polynomial.eval_zero, zero_add]
  rw [_root_.bernoulli_zero, _root_.bernoulli_one,
    _root_.bernoulli_two]
  rw [_root_.bernoulli_eq_zero_of_odd
    (by decide : Odd 3) (by decide : 1 < 3)]
  rw [_root_.bernoulli_eq_bernoulli'_of_ne_one
      (by decide : 4 ≠ 1),
    _root_.bernoulli'_four]
  rw [_root_.bernoulli_eq_zero_of_odd
    (by decide : Odd 5) (by decide : 1 < 5)]
  rw [hB6]
  rw [_root_.bernoulli_eq_zero_of_odd
    (by decide : Odd 7) (by decide : 1 < 7)]
  norm_num [Nat.choose]

/-! ## Sine series evaluations -/

/-- ∑ n≥1 sin(2πn/3)/n³ = 2π³/81. -/
private lemma sine_three :
    HasSum
      (fun n : ℕ =>
        (1 : ℝ) / (n : ℝ) ^ 3 *
          Real.sin (2 * Real.pi * n / 3))
      (2 * Real.pi ^ 3 / 81) := by
  apply (congr_arg₂ HasSum ?_ ?_).to_iff.mp <|
    hasSum_one_div_nat_pow_mul_sin (k := 1) (by norm_num)
      (show (1 / 3 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  · ext n
    ring_nf
  · have hx :
        (1 / 3 : ℝ) = (algebraMap ℚ ℝ) (1 / 3 : ℚ) := by
      norm_num
    rw [hx, mul_pow, Polynomial.eval_map,
      Polynomial.eval₂_at_apply,
      (by decide : 2 * 1 + 1 = 3), bernoulli3_third]
    norm_num [Nat.factorial]
    ring

/-- ∑ n≥1 sin(2πn/3)/n⁵ = 2π⁵/729. -/
private lemma sine_five :
    HasSum
      (fun n : ℕ =>
        (1 : ℝ) / (n : ℝ) ^ 5 *
          Real.sin (2 * Real.pi * n / 3))
      (2 * Real.pi ^ 5 / 729) := by
  apply (congr_arg₂ HasSum ?_ ?_).to_iff.mp <|
    hasSum_one_div_nat_pow_mul_sin (k := 2) (by norm_num)
      (show (1 / 3 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  · ext n
    ring_nf
  · have hx :
        (1 / 3 : ℝ) = (algebraMap ℚ ℝ) (1 / 3 : ℚ) := by
      norm_num
    rw [hx, mul_pow, Polynomial.eval_map,
      Polynomial.eval₂_at_apply,
      (by decide : 2 * 2 + 1 = 5), bernoulli5_third]
    norm_num [Nat.factorial]
    ring

/-- ∑ n≥1 sin(2πn/3)/n⁷ = 28π⁷/98415. -/
private lemma sine_seven :
    HasSum
      (fun n : ℕ =>
        (1 : ℝ) / (n : ℝ) ^ 7 *
          Real.sin (2 * Real.pi * n / 3))
      (28 * Real.pi ^ 7 / 98415) := by
  apply (congr_arg₂ HasSum ?_ ?_).to_iff.mp <|
    hasSum_one_div_nat_pow_mul_sin (k := 3) (by norm_num)
      (show (1 / 3 : ℝ) ∈ Set.Icc 0 1 by norm_num)
  · ext n
    ring_nf
  · have hx :
        (1 / 3 : ℝ) = (algebraMap ℚ ℝ) (1 / 3 : ℚ) := by
      norm_num
    rw [hx, mul_pow, Polynomial.eval_map,
      Polynomial.eval₂_at_apply,
      (by decide : 2 * 3 + 1 = 7), bernoulli7_third]
    norm_num [Nat.factorial]
    ring

/-! ## Character L-function values -/

/-- An auxiliary L-function using chi3 directly. -/
private noncomputable def characterLAt_chi3 (s : ℕ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else chi3 n / (n : ℝ) ^ s

/-- Relate characterLAt_chi3 to the sine series. -/
private lemma characterLAt_chi3_of_sine
    (s : ℕ) {S : ℝ}
    (hs : HasSum
      (fun n : ℕ =>
        (1 : ℝ) / (n : ℝ) ^ s *
          Real.sin (2 * Real.pi * n / 3)) S) :
    characterLAt_chi3 s = (2 / Real.sqrt 3) * S := by
  unfold characterLAt_chi3
  calc
    (∑' n : ℕ,
      if n = 0 then 0
      else chi3 n / (n : ℝ) ^ s) =
        ∑' n : ℕ,
          (2 / Real.sqrt 3) *
            ((1 : ℝ) / (n : ℝ) ^ s *
              Real.sin (2 * Real.pi * n / 3)) := by
      apply tsum_congr
      intro n
      by_cases hn : n = 0
      · subst n
        simp
      · rw [if_neg hn, chi3_eq_sin]
        ring
    _ = (2 / Real.sqrt 3) * S :=
      (hs.mul_left (2 / Real.sqrt 3)).tsum_eq

/-- L(3, χ₃) = 4π³/(81√3). -/
private lemma characterLAt_chi3_three :
    characterLAt_chi3 3 =
      4 * Real.pi ^ 3 / (81 * Real.sqrt 3) := by
  rw [characterLAt_chi3_of_sine 3 sine_three]
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsqrt]
  ring

/-- L(5, χ₃) = 4π⁵/(729√3). -/
private lemma characterLAt_chi3_five :
    characterLAt_chi3 5 =
      4 * Real.pi ^ 5 / (729 * Real.sqrt 3) := by
  rw [characterLAt_chi3_of_sine 5 sine_five]
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsqrt]
  ring

/-- L(7, χ₃) = 56π⁷/(98415√3). -/
private lemma characterLAt_chi3_seven :
    characterLAt_chi3 7 =
      56 * Real.pi ^ 7 / (98415 * Real.sqrt 3) := by
  rw [characterLAt_chi3_of_sine 7 sine_seven]
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsqrt]
  ring

/-- The Jacobi symbol (n/3) equals chi3 n. -/
private lemma jacobiSym_eq_chi3 (n : ℕ) :
    (jacobiSym (n : ℤ) 3 : ℝ) = chi3 n := by
  have hml : jacobiSym (n : ℤ) 3 = jacobiSym ((n : ℤ) % 3) 3 := jacobiSym.mod_left _ 3
  have h3 : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases h3 with h | h | h
  · have hz : (n : ℤ) % 3 = 0 := by omega
    rw [hml, hz, jacobiSym.zero_left (by norm_num)]
    simp [chi3, h]
  · have hz : (n : ℤ) % 3 = 1 := by omega
    rw [hml, hz, jacobiSym.one_left]
    simp [chi3, h]
  · have hz : (n : ℤ) % 3 = 2 := by omega
    have h2 : jacobiSym (2 : ℤ) 3 = -1 := by
      rw [jacobiSym.at_two (by decide)]; decide
    rw [hml, hz, h2]
    simp [chi3, h]

/-- characterLAt equals characterLAt_chi3 (they use the same underlying character). -/
private lemma characterLAt_eq_chi3 (s : ℕ) :
    characterLAt s = characterLAt_chi3 s := by
  unfold characterLAt characterLAt_chi3
  apply tsum_congr
  intro n
  by_cases hn : n = 0
  · simp [hn]
  · simp [hn, jacobiSym_eq_chi3]

/-- L(3, χ₃) = 4π³/(81√3). -/
private lemma characterLAt_three :
    characterLAt 3 =
      4 * Real.pi ^ 3 / (81 * Real.sqrt 3) := by
  rw [characterLAt_eq_chi3 3, characterLAt_chi3_three]

/-- L(5, χ₃) = 4π⁵/(729√3). -/
private lemma characterLAt_five :
    characterLAt 5 =
      4 * Real.pi ^ 5 / (729 * Real.sqrt 3) := by
  rw [characterLAt_eq_chi3 5, characterLAt_chi3_five]

/-- L(7, χ₃) = 56π⁷/(98415√3). -/
private lemma characterLAt_seven :
    characterLAt 7 =
      56 * Real.pi ^ 7 / (98415 * Real.sqrt 3) := by
  rw [characterLAt_eq_chi3 7, characterLAt_chi3_seven]

/-! ## The three coefficient values -/

/-- coefficient 2 = 1/108. -/
theorem coefficient_two : coefficient 2 = 1 / 108 := by
  have hG : Real.Gamma (2 : ℕ) = 1 := by
    norm_num [Real.Gamma_nat_eq_factorial]
  unfold coefficient
  rw [hG, zetaAt_two, characterLAt_three]
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hdenom : (2 * Real.pi / Real.sqrt 3) ^ 5 = 32 * Real.pi ^ 5 / (9 * Real.sqrt 3) := by
    calc
      (2 * Real.pi / Real.sqrt 3) ^ 5 = 2 ^ 5 * Real.pi ^ 5 / (Real.sqrt 3 ^ 5) := by
        field_simp [hsqrt, hpi, pow_succ]
      _ = 32 * Real.pi ^ 5 / (Real.sqrt 3 ^ 5) := by norm_num
      _ = 32 * Real.pi ^ 5 / (9 * Real.sqrt 3) := by
        have h2 : Real.sqrt 3 ^ 5 = 9 * Real.sqrt 3 := by
          calc
            Real.sqrt 3 ^ 5 = (Real.sqrt 3 ^ 2) ^ 2 * Real.sqrt 3 := by ring
            _ = 3 ^ 2 * Real.sqrt 3 := by rw [Real.sq_sqrt (by norm_num)]
            _ = 9 * Real.sqrt 3 := by norm_num
        rw [h2]
  rw [hdenom]
  field_simp [hsqrt, hpi]; ring

/-- coefficient 4 = 1/4320. -/
theorem coefficient_four : coefficient 4 = 1 / 4320 := by
  have hG : Real.Gamma (4 : ℕ) = 6 := by
    norm_num [Real.Gamma_nat_eq_factorial]
  unfold coefficient
  rw [hG, zetaAt_four, characterLAt_five]
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hdenom : (2 * Real.pi / Real.sqrt 3) ^ 9 = 512 * Real.pi ^ 9 / (81 * Real.sqrt 3) := by
    calc
      (2 * Real.pi / Real.sqrt 3) ^ 9 = 2 ^ 9 * Real.pi ^ 9 / (Real.sqrt 3 ^ 9) := by
        field_simp [hsqrt, hpi, pow_succ]
      _ = 512 * Real.pi ^ 9 / (Real.sqrt 3 ^ 9) := by norm_num
      _ = 512 * Real.pi ^ 9 / (81 * Real.sqrt 3) := by
        have h2 : Real.sqrt 3 ^ 9 = 81 * Real.sqrt 3 := by
          calc
            Real.sqrt 3 ^ 9 = (Real.sqrt 3 ^ 2) ^ 4 * Real.sqrt 3 := by ring
            _ = 3 ^ 4 * Real.sqrt 3 := by rw [Real.sq_sqrt (by norm_num)]
            _ = 81 * Real.sqrt 3 := by norm_num
        rw [h2]
  rw [hdenom]
  field_simp [hsqrt, hpi]; ring

/-- coefficient 6 = 1/38880. -/
theorem coefficient_six : coefficient 6 = 1 / 38880 := by
  have hG : Real.Gamma (6 : ℕ) = 120 := by
    norm_num [Real.Gamma_nat_eq_factorial]
  unfold coefficient
  rw [hG, zetaAt_six, characterLAt_seven]
  have hsqrt : Real.sqrt 3 ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hdenom : (2 * Real.pi / Real.sqrt 3) ^ 13 = 8192 * Real.pi ^ 13 / (729 * Real.sqrt 3) := by
    calc
      (2 * Real.pi / Real.sqrt 3) ^ 13 = 2 ^ 13 * Real.pi ^ 13 / (Real.sqrt 3 ^ 13) := by
        field_simp [hsqrt, hpi, pow_succ]
      _ = 8192 * Real.pi ^ 13 / (Real.sqrt 3 ^ 13) := by norm_num
      _ = 8192 * Real.pi ^ 13 / (729 * Real.sqrt 3) := by
        have h2 : Real.sqrt 3 ^ 13 = 729 * Real.sqrt 3 := by
          calc
            Real.sqrt 3 ^ 13 = (Real.sqrt 3 ^ 2) ^ 6 * Real.sqrt 3 := by ring
            _ = 3 ^ 6 * Real.sqrt 3 := by rw [Real.sq_sqrt (by norm_num)]
            _ = 729 * Real.sqrt 3 := by norm_num
        rw [h2]
  rw [hdenom]
  field_simp [hsqrt, hpi]; ring

end RNotes.PartI.Chapter07.Entry_7_3_1_Coefficients


