-- Prove2me | Definitions.hex_18.hex_a3.Def_RNotes_P2M_PartI_entry_9_4_2
-- name    : RNotes_P2M_PartI_entry_9_4_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T06:52:49.814731+00:00
-- url     : https://prove2.me/theorems/18a3c7f9-c219-566d-bb82-6545b9644cf4
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_9_4_2
-- statement:
--   Support module `RNotes.P2M.PartI.entry_9_4_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_9_4_2 of the rnote repository at 968ff9e5.

import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_85.hex_6a.Def_RNotes_PartII_Chapter06_Entry_6_3_2_Auxiliary
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_4_2`

Title: Pentagonal false theta specialization.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.2, p. 233, eq. (9.4.3).
Follows from: `RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.regularLocusIdentity`. Specialization a = 1 of `regularLocusIdentity` (same theorem as for entry_9_4_1): the left term becomes (-1)^n q^(n(n+1)/2)/(-q;q)_n and the right side g(1); `DenominatorAdmissible 1 q` holds on |q| < 1 since each factor is 1 + q^(k+1). Not a stand-alone rnote theorem. Confidence medium.
Difference: Obtained by instantiating `a := 1`; the admissibility hypothesis must be discharged (`finiteQPoch (-1 * q) q n ≠ 0` from `RNotes.finiteQPoch_ne_zero_of_norm_lt_one` with ‖-q‖ < 1).
Difference: The node adds `Summable` conjuncts for the left series and `ch09GTerm q 1`; these are not exported by rnote (see entry_9_4_1).
Difference: The node writes `qPoch (-q) q n`, rnote `finiteQPoch (-1 * q) q n` after specialization; `ch09G q 1` versus `partialThetaSeries 1 q` as in entry_9_4_1.
-/
namespace RamanujanLostNotebook.PartI

private theorem e942_finite (a q : ℂ) (n : ℕ) :
    qPoch a q n = RNotes.Upstream.finiteQPoch a q n := by
  unfold qPoch
  exact (RNotes.finiteQPoch_eq_prod_range a q n).symm

private theorem e942_triangular (n : ℕ) :
    RNotesQseries.triangular n = n * (n + 1) / 2 := by
  have h := RNotesQseries.two_mul_triangular n
  omega

private theorem e942_left (q : ℂ) (n : ℕ) :
    (((-1 : ℂ) ^ n) * q ^ (n * (n + 1) / 2)) / qPoch (-q) q n =
      RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.literalLeftTerm 1 q n := by
  unfold RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.literalLeftTerm
  rw [← e942_triangular, e942_finite]
  simp only [one_pow, one_mul, neg_one_mul, mul_one]

private theorem e942_right (q : ℂ) (n : ℕ) :
    ch09GTerm q 1 n =
      RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.partialThetaTerm 1 q n := by
  unfold ch09GTerm RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.partialThetaTerm
  rw [RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.partialThetaExponent_eq_printed]

private theorem e942_left_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ =>
      (((-1 : ℂ) ^ n) * q ^ (n * (n + 1) / 2)) / qPoch (-q) q n) := by
  have hinf : RNotes.qPochhammerInfinity (-q) q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by simpa only [norm_neg] using hq) hq
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) q hq hinf
  have hbase :
      Summable (fun n : ℕ =>
        ‖q ^ RNotesQseries.triangular n‖) := by
    simpa only [one_pow, one_mul] using
      (RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
        1 q (by norm_num) hq)
  have hmajor :
      Summable (fun n : ℕ =>
        C * ‖q ^ RNotesQseries.triangular n‖) :=
    hbase.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [e942_left q n]
  unfold RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.literalLeftTerm
  simp only [one_pow, one_mul, mul_one, div_eq_mul_inv,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow]
  have hmul :=
    mul_le_mul_of_nonneg_left (hC n)
      (norm_nonneg (q ^ RNotesQseries.triangular n))
  simpa only [norm_pow, neg_one_mul, mul_comm, mul_left_comm, mul_assoc,
    show q * (-1 : ℂ) = -q by ring] using hmul

theorem entry_9_4_2 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((((-1 : ℂ) ^ n) * (q ^ ((n * (n + 1)) / 2))) / (qPoch (-q) q n))) ∧
    Summable (ch09GTerm q 1) ∧
    (∑' n : ℕ, ((((-1 : ℂ) ^ n) * (q ^ ((n * (n + 1)) / 2))) / (qPoch (-q) q n))) = (ch09G q 1) := by
  have hden :
      RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.DenominatorAdmissible 1 q := by
    intro n
    simpa only [one_mul, neg_one_mul] using
      (RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) q
        (by simpa only [norm_neg] using hq) hq n)
  have hright :
      Summable (ch09GTerm q 1) := by
    have hs :=
      RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.partialThetaTerm_summable
        1 q hq
    exact hs.congr (fun n => (e942_right q n).symm)
  have heq :=
    RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.regularLocusIdentity
      1 q hq hden
  refine ⟨e942_left_summable q hq, hright, ?_⟩
  unfold RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.literalLeftSeries
    RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.partialThetaSeries at heq
  rw [ch09G]
  calc
    (∑' n : ℕ,
      (((-1 : ℂ) ^ n) * q ^ (n * (n + 1) / 2)) / qPoch (-q) q n) =
        ∑' n : ℕ,
          RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.literalLeftTerm 1 q n :=
      tsum_congr (e942_left q)
    _ = ∑' n : ℕ,
          RNotes.PartII.Chapter06.Entry_6_3_2_Auxiliary.partialThetaTerm 1 q n :=
      heq
    _ = ∑' n : ℕ, ch09GTerm q 1 n :=
      tsum_congr (fun n => (e942_right q n).symm)
end RamanujanLostNotebook.PartI


