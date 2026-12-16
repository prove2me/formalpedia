-- Prove2me | Definitions.hex_be.hex_2c.Def_RNotes_PartII_Chapter05_Entry_5_4_4_Fubini
-- name    : RNotes_PartII_Chapter05_Entry_5_4_4_Fubini
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:25:01.591749+00:00
-- url     : https://prove2.me/theorems/be2ca36c-0f98-5540-b936-bbbf0050936c
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_4_4_Fubini
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_4_4_Fubini` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 11 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_4_4_Fubini of the rnote repository at ff7e780a.

import Definitions.hex_71.hex_93.Def_RNotes_PartII_Chapter05_Entry_5_4_4_QGauss
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 5.4.4: absolute convergence and Fubini

This module supplies the analytic justification for interchanging the two
natural-number sums in equation (5.4.9).  The Gaussian coefficients and the
reciprocal finite Euler factors have bounds uniform in both indices, while
the remaining majorant separates into a geometric factor and a quadratic
theta tail.
-/

namespace RNotes.PartII.Chapter05.Entry_5_4_4

open RNotes

noncomputable section

/-- Gaussian binomial coefficients with a fixed base in the open unit disk
have one norm bound uniform in both indices. -/
theorem exists_gaussianBinomial_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ,
      ‖Upstream.gaussianBinomial (q ^ 2) N k‖ ≤ C := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C, hC0, hC⟩ :=
    Chapter01.Entry_1_6_4.exists_power_qBinomialCoefficient_norm_bound
      (q ^ 2) hq2
  refine ⟨C, hC0, fun N k => ?_⟩
  by_cases hk : k ≤ N
  · have h := hC (N - k + 1) k
    rw [Chapter01.Entry_1_6_4.power_qBinomialCoefficient_eq_gaussian
      (q ^ 2) (N - k) k hq2] at h
    simpa [show N - k + k = N by omega] using h
  · have hNk : N < k := Nat.lt_of_not_ge hk
    rw [Upstream.gaussianBinomial_eq_zero_of_lt (q ^ 2) hNk, norm_zero]
    exact hC0

/-- Uniform geometric bound for the fixed-column inner summand. -/
theorem exists_adjacentInnerTerm_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j N : ℕ,
      ‖adjacentInnerTerm q j N‖ ≤ C * ‖q‖ ^ N := by
  obtain ⟨B, hB0, hB⟩ := exists_gaussianBinomial_norm_bound q hq
  have hden : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by simpa using hq) hq
  obtain ⟨D, hD⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) q hq hden
  have hD0 : 0 ≤ D :=
    (norm_nonneg (Upstream.finiteQPoch (-q) q 0)⁻¹).trans (hD 0)
  refine ⟨2 * B * D, mul_nonneg (mul_nonneg (by norm_num) hB0) hD0,
    fun j N => ?_⟩
  have hqpow : ‖q ^ (2 * j + 1)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have hkernel : ‖adjacentGaussianKernel q N j‖ ≤ 2 * B := by
    have hcenter : ‖centeredGaussianCoefficient q N j‖ ≤ B := by
      exact hB (2 * N) (N + j)
    have hcenterSucc : ‖centeredGaussianCoefficient q N (j + 1)‖ ≤ B := by
      exact hB (2 * N) (N + (j + 1))
    have hproduct :
        ‖q ^ (2 * j + 1)‖ * ‖centeredGaussianCoefficient q N (j + 1)‖ ≤
          1 * B :=
      mul_le_mul hqpow hcenterSucc (norm_nonneg _) zero_le_one
    rw [adjacentGaussianKernel]
    calc
      ‖centeredGaussianCoefficient q N j -
          q ^ (2 * j + 1) * centeredGaussianCoefficient q N (j + 1)‖ ≤
          ‖centeredGaussianCoefficient q N j‖ +
            ‖q ^ (2 * j + 1) * centeredGaussianCoefficient q N (j + 1)‖ :=
        norm_sub_le _ _
      _ ≤ B + 1 * B := by
        rw [norm_mul]
        exact add_le_add hcenter hproduct
      _ = 2 * B := by ring
  simp only [adjacentInnerTerm, div_eq_mul_inv, norm_mul, norm_pow]
  have hfirst :
      ‖q‖ ^ N * ‖adjacentGaussianKernel q N j‖ ≤ ‖q‖ ^ N * (2 * B) :=
    mul_le_mul_of_nonneg_left hkernel (pow_nonneg (norm_nonneg q) N)
  have hall := mul_le_mul hfirst (hD (2 * N + 1))
    (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg q) N)
      (mul_nonneg (by norm_num) hB0))
  calc
    ‖q‖ ^ N * ‖adjacentGaussianKernel q N j‖ *
          ‖(Upstream.finiteQPoch (-q) q (2 * N + 1))⁻¹‖ ≤
        ‖q‖ ^ N * (2 * B) * D := by
      exact hall
    _ = (2 * B * D) * ‖q‖ ^ N := by ring

/-- The positive Laurent half of the double series in (5.4.9). -/
noncomputable def positiveDoubleTerm (a q : ℂ) (N j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2) * adjacentInnerTerm q j N

/-- The double series is absolutely summable. -/
theorem positiveDoubleTerm_summable
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Function.uncurry (positiveDoubleTerm a q)) := by
  obtain ⟨C, hC0, hC⟩ := exists_adjacentInnerTerm_norm_bound q hq
  have hgeom := summable_geometric_of_lt_one (norm_nonneg q) hq
  have htheta :=
    Chapter04.Entry_4_2_1.summable_pow_mul_square ‖a‖ q (norm_nonneg a) hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      C * ‖q‖ ^ p.1 * (‖a‖ ^ p.2 * ‖q ^ (p.2 ^ 2)‖)) := by
    simpa [mul_assoc] using
      (hgeom.mul_of_nonneg htheta
        (fun _ => pow_nonneg (norm_nonneg q) _)
        (fun _ => mul_nonneg (pow_nonneg (norm_nonneg a) _) (norm_nonneg _))).mul_left C
  apply hmajor.of_norm_bounded
  rintro ⟨N, j⟩
  simp only [Function.uncurry_apply_pair, positiveDoubleTerm, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow]
  have hmul := mul_le_mul_of_nonneg_left (hC j N)
    (mul_nonneg (pow_nonneg (norm_nonneg a) j) (norm_nonneg (q ^ (j ^ 2))))
  calc
    1 * ‖a‖ ^ j * ‖q‖ ^ (j ^ 2) * ‖adjacentInnerTerm q j N‖ =
        (‖a‖ ^ j * ‖q ^ (j ^ 2)‖) * ‖adjacentInnerTerm q j N‖ := by
      rw [norm_pow]
      ring
    _ ≤ (‖a‖ ^ j * ‖q ^ (j ^ 2)‖) * (C * ‖q‖ ^ N) := hmul
    _ = C * ‖q‖ ^ N * (‖a‖ ^ j * ‖q‖ ^ (j ^ 2)) := by
      rw [norm_pow]
      ring

theorem positiveDoubleTerm_eq_rowTerm
    (a q : ℂ) (N j : ℕ) :
    positiveDoubleTerm a q N j =
      adjacentLaurentTerm a q N j * q ^ N /
        Upstream.finiteQPoch (-q) q (2 * N + 1) := by
  unfold positiveDoubleTerm adjacentLaurentTerm adjacentInnerTerm
  ring

@[simp] theorem positiveDoubleTerm_eq_zero_of_lt
    (a q : ℂ) (N j : ℕ) (hN : N < j) :
    positiveDoubleTerm a q N j = 0 := by
  simp [positiveDoubleTerm, adjacentInnerTerm_eq_zero_of_lt q j N hN]

/-- Each finite row of (5.4.9) is its zero-extended `tsum`. -/
theorem positiveDoubleRow_eq
    (a q : ℂ) (N : ℕ) :
    (∑' j : ℕ, positiveDoubleTerm a q N j) =
      adjacentLaurentSum a q N * q ^ N /
        Upstream.finiteQPoch (-q) q (2 * N + 1) := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · unfold adjacentLaurentSum
    calc
      (∑ j ∈ Finset.range (N + 1), positiveDoubleTerm a q N j) =
          ∑ j ∈ Finset.range (N + 1),
            adjacentLaurentTerm a q N j * q ^ N /
              Upstream.finiteQPoch (-q) q (2 * N + 1) := by
        apply Finset.sum_congr rfl
        intro j _hj
        exact positiveDoubleTerm_eq_rowTerm a q N j
      _ = (∑ j ∈ Finset.range (N + 1), adjacentLaurentTerm a q N j) *
            q ^ N / Upstream.finiteQPoch (-q) q (2 * N + 1) := by
        simp only [div_eq_mul_inv]
        rw [Finset.sum_mul, Finset.sum_mul]
  · intro j hj
    apply positiveDoubleTerm_eq_zero_of_lt
    simpa [Finset.mem_range, Nat.lt_succ_iff] using hj

/-- Each column is equation (5.4.10) multiplied by its Laurent monomial. -/
theorem positiveDoubleColumn_eq
    (a q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    (∑' N : ℕ, positiveDoubleTerm a q N j) =
      (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2 + j) := by
  calc
    (∑' N : ℕ, positiveDoubleTerm a q N j) =
        ((-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2)) *
          adjacentInnerSeries q j := by
      rw [adjacentInnerSeries, ← tsum_mul_left]
      apply tsum_congr
      intro N
      rfl
    _ = ((-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2)) * q ^ j := by
      rw [equation_5_4_10 q hq j]
    _ = (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2 + j) := by
      rw [pow_add]
      ring

/-- The positive Laurent half of (5.4.9), justified by absolute Fubini. -/
theorem positiveLaurentSeries_eq
    (a q : ℂ) (hq : ‖q‖ < 1) :
    (∑' N : ℕ, adjacentLaurentSum a q N * q ^ N /
        Upstream.finiteQPoch (-q) q (2 * N + 1)) =
      ∑' j : ℕ, (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2 + j) := by
  have hdouble := positiveDoubleTerm_summable a q hq
  calc
    (∑' N : ℕ, adjacentLaurentSum a q N * q ^ N /
          Upstream.finiteQPoch (-q) q (2 * N + 1)) =
        ∑' N : ℕ, ∑' j : ℕ, positiveDoubleTerm a q N j := by
      apply tsum_congr
      intro N
      exact (positiveDoubleRow_eq a q N).symm
    _ = ∑' j : ℕ, ∑' N : ℕ, positiveDoubleTerm a q N j :=
      hdouble.tsum_comm.symm
    _ = ∑' j : ℕ, (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2 + j) := by
      apply tsum_congr
      exact positiveDoubleColumn_eq a q hq

/-- Absolute summability of the outer-row series used in the capstone. -/
theorem positiveLaurentRow_summable
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun N : ℕ => adjacentLaurentSum a q N * q ^ N /
      Upstream.finiteQPoch (-q) q (2 * N + 1)) := by
  have hrows : Summable (fun N : ℕ =>
      ∑' j : ℕ, positiveDoubleTerm a q N j) := by
    simpa only [Function.uncurry_apply_pair] using
      (positiveDoubleTerm_summable a q hq).prod
  apply hrows.congr
  intro N
  exact positiveDoubleRow_eq a q N

/-- The one-sided quadratic Laurent series is absolutely summable. -/
theorem positiveQuadraticTerm_summable
    (a q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun j : ℕ =>
      (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2 + j)) := by
  have hmajor :=
    Chapter04.Entry_4_2_1.summable_pow_mul_square ‖a‖ q (norm_nonneg a) hq
  apply hmajor.of_norm_bounded
  intro j
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  have hqj : ‖q‖ ^ j ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  rw [pow_add]
  have hinner : ‖q‖ ^ (j ^ 2) * ‖q‖ ^ j ≤ ‖q‖ ^ (j ^ 2) :=
    mul_le_of_le_one_right (pow_nonneg (norm_nonneg q) (j ^ 2)) hqj
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_left hinner (pow_nonneg (norm_nonneg a) j)

end

end RNotes.PartII.Chapter05.Entry_5_4_4


