-- Prove2me | Definitions.hex_a8.hex_33.Def_RNotes_PartII_Chapter05_Entry_5_4_4_Finite
-- name    : RNotes_PartII_Chapter05_Entry_5_4_4_Finite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:42:46.875045+00:00
-- url     : https://prove2.me/theorems/a833964e-e536-5b44-9341-b9e09dbaecbf
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_4_4_Finite
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_4_4_Finite` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_4_4_Finite of the rnote repository at ff7e780a.

import Definitions.hex_fc.hex_1e.Def_RNotes_PartII_Chapter05_Entry_5_3_1_Finite
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 5.4.4: finite Laurent expansion

This module proves equation (5.4.8) independently of the analytic q-Gauss
and Fubini layers used by the entry's capstone.
-/

namespace RNotes.PartII.Chapter05.Entry_5_4_4

open RNotes

noncomputable section

/-! ## Finite Laurent expansion -/

/-- The numerator product in (5.4.8) is the centered Gaussian block from the
finite Jacobi triple product, with parameter `-a`.  This is the finite producer
for the source's alternating Laurent coefficients. -/
theorem finiteProduct_eq_centeredGaussian
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) (hq0 : q ≠ 0) :
    Upstream.finiteQPoch (a * q) (q ^ 2) N *
        Upstream.finiteQPoch (q / a) (q ^ 2) N =
      RNotesQseries.PartI.Ch03.gaussianWeightedSymmetricPartial
        q (-a) N N := by
  have h := Entry_5_3_1.finiteNumerator_eq_gaussianWeightedSymmetricPartial
    (-a) q (neg_ne_zero.mpr ha) hq0 N
  have hdiv : -q / -a = q / a := by
    field_simp [ha]
  rw [hdiv] at h
  simpa only [neg_mul, neg_neg] using h

private noncomputable def positiveLaurentTerm
    (a q : ℂ) (N j : ℕ) : ℂ :=
  (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2) *
    Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + j)

private noncomputable def negativeLaurentTerm
    (a q : ℂ) (N j : ℕ) : ℂ :=
  (-1 : ℂ) ^ (j + 1) * (a⁻¹) ^ (j + 1) *
    q ^ ((j + 1) ^ 2) *
    Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + (j + 1))

private theorem finiteQPoch_zero_zero (n : ℕ) :
    Upstream.finiteQPoch (0 : ℂ) 0 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, ih]
      simp

private theorem finiteEuler_zero (n : ℕ) :
    Upstream.finiteQPochhammer (0 : ℂ) n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [Upstream.finiteQPochhammer, Nat.succ_eq_add_one, ih]

private theorem gaussianBinomial_zero_of_le
    (n k : ℕ) (hk : k ≤ n) :
    Upstream.gaussianBinomial (0 : ℂ) n k = 1 := by
  have h := Upstream.gaussianBinomial_mul_finiteQPochhammer
    (0 : ℂ) n k hk
  simpa only [finiteEuler_zero, mul_one] using h

private theorem gaussianWeightedPairTerm_eq
    (a q : ℂ) (N r : ℕ) (hr : r < N) :
    RNotesQseries.PartI.Ch03.gaussianWeightedPairTerm
        q (-a) N r =
      negativeLaurentTerm a q N r +
        positiveLaurentTerm a q N (r + 1) := by
  have hsymm := Upstream.gaussianBinomial_symm
    (q ^ 2) (2 * N) (N - (r + 1)) (by omega)
  have hcenter :
      2 * N - (N - (r + 1)) = N + (r + 1) := by
    omega
  rw [hcenter] at hsymm
  have hsymm' :
      RNotesQseries.gaussianBinom (q ^ 2) (2 * N) (N - (r + 1)) =
        RNotesQseries.gaussianBinom (q ^ 2) (2 * N) (N + (r + 1)) :=
    hsymm

  have haNeg :
      (-a) ^ (-(((r + 1 : ℕ) : ℤ))) =
        (-1 : ℂ) ^ (r + 1) * (a⁻¹) ^ (r + 1) := by
    rw [zpow_neg, zpow_natCast]
    calc
      ((-a) ^ (r + 1))⁻¹ = ((-a)⁻¹) ^ (r + 1) :=
        (inv_pow (-a) (r + 1)).symm
      _ = (-(a⁻¹)) ^ (r + 1) := by rw [inv_neg]
      _ = (((-1 : ℂ) * a⁻¹) ^ (r + 1)) := by
        congr 1
        ring
      _ = (-1 : ℂ) ^ (r + 1) * (a⁻¹) ^ (r + 1) := by
        rw [mul_pow]

  have haPos :
      (-a) ^ (((r + 1 : ℕ) : ℤ)) =
        (-1 : ℂ) ^ (r + 1) * a ^ (r + 1) := by
    rw [zpow_natCast]
    rw [show -a = (-1 : ℂ) * a by ring, mul_pow]

  have hqNeg :
      q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2) =
        q ^ ((r + 1) ^ 2) := by
    have hexp :
        (-(((r + 1 : ℕ) : ℤ))) ^ 2 =
          (((r + 1) ^ 2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp]
    exact zpow_natCast q ((r + 1) ^ 2)

  have hqPos :
      q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2) =
        q ^ ((r + 1) ^ 2) := by
    have hexp :
        (((r + 1 : ℕ) : ℤ)) ^ 2 =
          (((r + 1) ^ 2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp]
    exact zpow_natCast q ((r + 1) ^ 2)

  simp only [
    RNotesQseries.PartI.Ch03.gaussianWeightedPairTerm,
    negativeLaurentTerm, positiveLaurentTerm]
  rw [hsymm', haNeg, haPos, hqNeg, hqPos]
  ring

private theorem targetSums_eq_symmetricPartial
    (a q : ℂ) (N : ℕ) :
    (∑ j ∈ Finset.range (N + 1), positiveLaurentTerm a q N j) +
        (∑ j ∈ Finset.range N, negativeLaurentTerm a q N j) =
      RNotesQseries.PartI.Ch03.gaussianWeightedSymmetricPartial
        q (-a) N N := by
  have hpairs :
      (∑ r ∈ Finset.range N,
        RNotesQseries.PartI.Ch03.gaussianWeightedPairTerm
          q (-a) N r) =
        (∑ r ∈ Finset.range N, negativeLaurentTerm a q N r) +
          ∑ r ∈ Finset.range N, positiveLaurentTerm a q N (r + 1) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r hr
    exact gaussianWeightedPairTerm_eq a q N r
      (Finset.mem_range.mp hr)
  rw [Finset.sum_range_succ']
  have hzero :
      positiveLaurentTerm a q N 0 =
        Upstream.gaussianBinomial (q ^ 2) (2 * N) N := by
    simp [positiveLaurentTerm]
  rw [hzero]
  rw [RNotesQseries.PartI.Ch03.gaussianWeightedSymmetricPartial,
    RNotesQseries.PartI.Ch03.gaussianWeightedPairPartial, hpairs]
  ring

/-- Equation (5.4.8), split into its nonnegative and negative Laurent
halves. -/
theorem finiteLaurentExpansion
    (a q : ℂ) (N : ℕ) (ha : a ≠ 0) :
    Upstream.finiteQPoch (a * q) (q ^ 2) N *
        Upstream.finiteQPoch (q / a) (q ^ 2) N =
      (∑ j ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2) *
          Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + j)) +
      (∑ j ∈ Finset.range N,
        (-1 : ℂ) ^ (j + 1) * (a⁻¹) ^ (j + 1) *
          q ^ ((j + 1) ^ 2) *
          Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + j + 1)) := by
  by_cases hq0 : q = 0
  · subst q
    simp only [mul_zero, zero_div,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    have hposdef :
        (∑ j ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ j * a ^ j * 0 ^ (j ^ 2) *
            Upstream.gaussianBinomial 0 (2 * N) (N + j)) =
          ∑ j ∈ Finset.range (N + 1), positiveLaurentTerm a 0 N j := by
      apply Finset.sum_congr rfl
      intro j _hj
      simp only [positiveLaurentTerm, zero_pow (by norm_num : (2 : ℕ) ≠ 0)]
    have hnegdef :
        (∑ j ∈ Finset.range N,
          (-1 : ℂ) ^ (j + 1) * (a⁻¹) ^ (j + 1) *
            0 ^ ((j + 1) ^ 2) *
            Upstream.gaussianBinomial 0 (2 * N) (N + j + 1)) =
          ∑ j ∈ Finset.range N, negativeLaurentTerm a 0 N j := by
      apply Finset.sum_congr rfl
      intro j _hj
      simp only [negativeLaurentTerm,
        zero_pow (by norm_num : (2 : ℕ) ≠ 0), Nat.add_assoc]
    rw [hposdef, hnegdef]
    have hcenter :
        Upstream.gaussianBinomial (0 : ℂ) (2 * N) N = 1 :=
      gaussianBinomial_zero_of_le (2 * N) N (by omega)
    have hpositiveTail :
        (∑ j ∈ Finset.range N,
          positiveLaurentTerm a 0 N (j + 1)) = 0 := by
      apply Finset.sum_eq_zero
      intro j _hj
      have hsquare : (j + 1) ^ 2 ≠ 0 := by positivity
      simp [positiveLaurentTerm, zero_pow hsquare]
    have hpositive :
        (∑ j ∈ Finset.range (N + 1),
          positiveLaurentTerm a 0 N j) = 1 := by
      rw [Finset.sum_range_succ', hpositiveTail]
      simp [positiveLaurentTerm, hcenter]
    have hnegative :
        (∑ j ∈ Finset.range N,
          negativeLaurentTerm a 0 N j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _hj
      have hsquare : (j + 1) ^ 2 ≠ 0 := by positivity
      simp [negativeLaurentTerm, zero_pow hsquare]
    rw [hpositive, hnegative]
    rw [finiteQPoch_zero_zero]
    norm_num
  · calc
      Upstream.finiteQPoch (a * q) (q ^ 2) N *
            Upstream.finiteQPoch (q / a) (q ^ 2) N =
          RNotesQseries.PartI.Ch03.gaussianWeightedSymmetricPartial
            q (-a) N N :=
        finiteProduct_eq_centeredGaussian a q N ha hq0
      _ =
          (∑ j ∈ Finset.range (N + 1),
            (-1 : ℂ) ^ j * a ^ j * q ^ (j ^ 2) *
              Upstream.gaussianBinomial (q ^ 2) (2 * N) (N + j)) +
          (∑ j ∈ Finset.range N,
            (-1 : ℂ) ^ (j + 1) * (a⁻¹) ^ (j + 1) *
              q ^ ((j + 1) ^ 2) *
              Upstream.gaussianBinomial
                (q ^ 2) (2 * N) (N + j + 1)) := by
        simpa [positiveLaurentTerm, negativeLaurentTerm,
          Nat.add_assoc] using
          (targetSums_eq_symmetricPartial a q N).symm


end

end RNotes.PartII.Chapter05.Entry_5_4_4


