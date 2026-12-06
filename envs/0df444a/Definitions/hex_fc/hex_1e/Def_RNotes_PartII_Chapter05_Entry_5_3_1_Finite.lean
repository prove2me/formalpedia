-- Prove2me | Definitions.hex_fc.hex_1e.Def_RNotes_PartII_Chapter05_Entry_5_3_1_Finite
-- name    : RNotes_PartII_Chapter05_Entry_5_3_1_Finite
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:17:32.648891+00:00
-- url     : https://prove2.me/theorems/fc1e7fb9-bc9c-52cf-a1a3-48f7e5882ad3
-- title:
--   Lost Notebook formalization support module PartII.Chapter05.Entry_5_3_1_Finite
-- statement:
--   Support module `RNotes.PartII.Chapter05.Entry_5_3_1_Finite` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter05.Entry_5_3_1_Finite of the rnote repository at 10f18208.

import Definitions.hex_4f.hex_f3.Def_RNotes_PartII_Chapter04_Entry_4_3_1_Limit
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 5.3.1: the finite Bailey pair

The first Bailey pair in Section 5.2 is relative to `1` in base `q^2`.
Its alpha sequence is the symmetric Laurent polynomial
`(a^r + a^(-r))*q^(r^2)` away from the zero index, and its beta sequence is
the product quotient printed in Entry 5.3.1.  This file proves the finite
Bailey relation before any infinite-series limit is taken.
-/

namespace RNotes.PartII.Chapter05.Entry_5_3_1

open RNotes
open scoped BigOperators

noncomputable section

/-- The alpha sequence in the source's first Section 5.2 Bailey pair. -/
noncomputable def sourceAlpha (a q : ℂ) : ℕ → ℂ
  | 0 => 1
  | n + 1 =>
      (a ^ (n + 1) + a⁻¹ ^ (n + 1)) * q ^ ((n + 1) ^ 2)

@[simp] theorem sourceAlpha_zero (a q : ℂ) :
    sourceAlpha a q 0 = 1 := rfl

@[simp] theorem sourceAlpha_succ (a q : ℂ) (n : ℕ) :
    sourceAlpha a q (n + 1) =
      (a ^ (n + 1) + a⁻¹ ^ (n + 1)) * q ^ ((n + 1) ^ 2) := rfl

/-- The beta sequence obtained by the finite q-binomial evaluation in
Section 5.2. -/
noncomputable def sourceBeta (a q : ℂ) (N : ℕ) : ℂ :=
  Upstream.finiteQPoch (-a * q) (q ^ 2) N *
      Upstream.finiteQPoch (-q / a) (q ^ 2) N /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N)

/-- The Bailey sum relative to `1` in base `q^2`, written in the exact shape
consumed by the source-neutral limiting theorem from Entry 4.3.1. -/
noncomputable def baileySum (a q : ℂ) (N : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (N + 1),
    sourceAlpha a q r /
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - r) *
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + r))

/-- Every Euler prefix in the finite Bailey denominator is nonzero on the
chapter disk. -/
theorem finiteBaileyDenominators
    (q : ℂ) (hq : ‖q‖ < 1) (N r : ℕ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - r) ≠ 0 ∧
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + r) ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact ⟨finiteEulerPochhammer_ne_zero (q ^ 2) hq2 (N - r),
    finiteEulerPochhammer_ne_zero (q ^ 2) hq2 (N + r)⟩

/-- Dividing the central finite Euler product by a Bailey denominator gives
the corresponding centered Gaussian coefficient. -/
theorem finiteBaileyCoefficient
    (q : ℂ) (hq : ‖q‖ < 1) (N r : ℕ) (hr : r ≤ N) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) /
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - r) *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + r)) =
      Upstream.gaussianBinomial (q ^ 2) (2 * N) (N - r) := by
  have hden := finiteBaileyDenominators q hq N r
  have hgauss := Upstream.gaussianBinomial_mul_finiteQPochhammer
    (q ^ 2) (2 * N) (N - r) (by omega)
  have hsub : 2 * N - (N - r) = N + r := by omega
  rw [hsub] at hgauss
  rw [div_eq_iff (mul_ne_zero hden.1 hden.2)]
  simp only [RNotesQseries.qPoch_q_eq_qPochhammer]
  simpa only [mul_assoc] using hgauss.symm

/-- The source alpha term, after clearing the common finite Euler product,
is the corresponding pair in the centered finite-JTP block. -/
theorem cleared_sourceAlpha_succ_eq_gaussianPair
    (a q : ℂ) (hq : ‖q‖ < 1) (N r : ℕ) (hr : r + 1 ≤ N) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) *
        (sourceAlpha a q (r + 1) /
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - (r + 1)) *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + (r + 1)))) =
      RNotesQseries.PartI.Ch03.gaussianWeightedPairTerm q a N r := by
  have hcoef := finiteBaileyCoefficient q hq N (r + 1) hr
  rw [show
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) *
        (sourceAlpha a q (r + 1) /
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - (r + 1)) *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + (r + 1)))) =
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) /
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - (r + 1)) *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + (r + 1)))) *
        sourceAlpha a q (r + 1) by ring,
    hcoef]
  simp only [sourceAlpha_succ,
    RNotesQseries.PartI.Ch03.gaussianWeightedPairTerm]
  have hsymm := Upstream.gaussianBinomial_symm
    (q ^ 2) (2 * N) (N - (r + 1)) (by omega)
  have hcenter : 2 * N - (N - (r + 1)) = N + (r + 1) := by omega
  rw [hcenter] at hsymm
  have hsymm' :
      RNotesQseries.gaussianBinom (q ^ 2) (2 * N) (N - (r + 1)) =
        RNotesQseries.gaussianBinom (q ^ 2) (2 * N) (N + (r + 1)) :=
    hsymm
  rw [← hsymm']
  have haNeg : a ^ (-(((r + 1 : ℕ) : ℤ))) = a⁻¹ ^ (r + 1) := by
    rw [zpow_neg]
    rw [zpow_natCast]
    exact (inv_pow a (r + 1)).symm
  have haPos : a ^ (((r + 1 : ℕ) : ℤ)) = a ^ (r + 1) :=
    zpow_natCast a (r + 1)
  have hqNeg : q ^ ((-(((r + 1 : ℕ) : ℤ))) ^ 2) = q ^ ((r + 1) ^ 2) := by
    have hexp : (-(((r + 1 : ℕ) : ℤ))) ^ 2 = (((r + 1) ^ 2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp]
    exact zpow_natCast q ((r + 1) ^ 2)
  have hqPos : q ^ ((((r + 1 : ℕ) : ℤ)) ^ 2) = q ^ ((r + 1) ^ 2) := by
    have hexp : (((r + 1 : ℕ) : ℤ)) ^ 2 = (((r + 1) ^ 2 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hexp]
    exact zpow_natCast q ((r + 1) ^ 2)
  rw [haNeg, haPos, hqNeg, hqPos]
  ring

/-- The zero alpha term gives the central Gaussian coefficient after clearing
the common finite Euler product. -/
theorem cleared_sourceAlpha_zero_eq_gaussianCenter
    (a q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) *
        (sourceAlpha a q 0 /
          (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) N)) =
      Upstream.gaussianBinomial (q ^ 2) (2 * N) N := by
  have hcoef := finiteBaileyCoefficient q hq N 0 (by omega)
  calc
    _ = Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) /
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) N) := by
      rw [sourceAlpha_zero, div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by simpa using hcoef

/-- Clearing the common finite Euler product turns the entire Bailey sum into
the centered Gaussian block used by the finite Jacobi triple product. -/
theorem cleared_baileySum_eq_gaussianWeightedSymmetricPartial
    (a q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) * baileySum a q N =
      RNotesQseries.PartI.Ch03.gaussianWeightedSymmetricPartial q a N N := by
  simp only [baileySum, Finset.mul_sum]
  rw [Finset.sum_range_succ']
  rw [RNotesQseries.PartI.Ch03.gaussianWeightedSymmetricPartial,
    RNotesQseries.PartI.Ch03.gaussianWeightedPairPartial]
  simp only [Nat.sub_zero, Nat.add_zero]
  rw [cleared_sourceAlpha_zero_eq_gaussianCenter a q hq N]
  rw [add_comm]
  apply congrArg (Upstream.gaussianBinomial (q ^ 2) (2 * N) N + ·)
  apply Finset.sum_congr rfl
  intro r hr
  exact cleared_sourceAlpha_succ_eq_gaussianPair a q hq N r (by
    simpa using Finset.mem_range.mp hr)

/-- The finite Jacobi triple product evaluates the cleared Bailey sum to the
two numerator products printed in Section 5.2. -/
theorem finiteNumerator_eq_gaussianWeightedSymmetricPartial
    (a q : ℂ) (ha : a ≠ 0) (hq0 : q ≠ 0) (N : ℕ) :
    Upstream.finiteQPoch (-a * q) (q ^ 2) N *
        Upstream.finiteQPoch (-q / a) (q ^ 2) N =
      RNotesQseries.PartI.Ch03.gaussianWeightedSymmetricPartial q a N N := by
  have hjtp := RNotesQseries.PartI.Ch03.finite_jacobi_triple_product
    (q ^ 2) (-(a * q)) (neg_ne_zero.mpr (mul_ne_zero ha hq0))
      (pow_ne_zero 2 hq0) N
  have hparam : (-(a * q))⁻¹ * q ^ 2 = -q / a := by
    field_simp [ha, hq0]
  rw [hparam] at hjtp
  rw [RNotesQseries.PartI.Ch03.finiteJTPRHS_qsq_neg_zq q a hq0 N] at hjtp
  rw [RNotesQseries.PartI.Ch03.gaussianWeightedSymmetricPartial_eq_weightedLaurentNatSum
    q a N]
  first | exact hjtp
        | (have hsimpa_aux := hjtp; simp [RNotesQseries.PartI.Ch03.gaussianWeightedLaurentSummand] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := hjtp; simp [RNotesQseries.PartI.Ch03.gaussianWeightedLaurentSummand] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta RNotesQseries.PartI.Ch03.gaussianWeightedLaurentSummand; simpa [RNotesQseries.PartI.Ch03.gaussianWeightedLaurentSummand] using hjtp)
        | simpa [RNotesQseries.PartI.Ch03.gaussianWeightedLaurentSummand] using hjtp

/-- The first Section 5.2 Bailey pair is a Bailey pair relative to `1` in
base `q^2`, stated pointwise in the source-neutral finite-sum interface. -/
theorem sourceBeta_eq_baileySum
    (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    sourceBeta a q N = baileySum a q N := by
  by_cases hq0 : q = 0
  · subst q
    have hzero : ∀ n : ℕ, RNotesQseries.qPochhammer (0 : ℂ) n = 1 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [RNotesQseries.qPochhammer_succ, ih]
          simp
    simp only [sourceBeta, baileySum]
    simp only [mul_zero, neg_zero, zero_div, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      RNotesQseries.qPoch_q_eq_qPochhammer]
    rw [hzero (2 * N)]
    simp only [one_mul, hzero, div_one]
    rw [Finset.sum_eq_single 0]
    · simp [sourceAlpha]
    · intro n hn hn0
      cases n with
      | zero => exact (hn0 rfl).elim
      | succ n => simp [sourceAlpha]
    · simp
  · have hden : Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * N) ≠ 0 :=
      (finiteBaileyDenominators q hq (2 * N) 0).1
    rw [sourceBeta]
    rw [div_eq_iff hden]
    rw [finiteNumerator_eq_gaussianWeightedSymmetricPartial a q ha hq0 N]
    simpa [mul_comm] using
      (cleared_baileySum_eq_gaussianWeightedSymmetricPartial a q hq N).symm

end

end RNotes.PartII.Chapter05.Entry_5_3_1


