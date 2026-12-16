-- Prove2me | Definitions.hex_e3.hex_e7.Def_RNotes_P2M_PartII_entry_3_4_6_aux
-- name    : RNotes_P2M_PartII_entry_3_4_6_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:42:31.434701+00:00
-- url     : https://prove2.me/theorems/e3e7efd0-fef1-5206-912d-99ae706099a5
-- title:
--   Lost Notebook formalization support module P2M.PartII.entry_3_4_6_aux
-- statement:
--   Support module `RNotes.P2M.PartII.entry_3_4_6_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartII.entry_3_4_6_aux of the rnote repository at ff7e780a.

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_df.hex_8c.Def_RamanujanLostNotebook_PartII_shared_qPochInf
import Definitions.hex_99.hex_8b.Def_RNotes_P2M_PartII_entry_3_5_1_aux
import Definitions.hex_5a.hex_0f.Def_RNotes_PartII_Chapter03_Entry_3_4_6
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Auxiliaries for the Part II node `entry_3_4_6`.

The node's identity is the rnote theorem
`RNotes.PartII.Chapter03.Entry_3_4_6.statement_of_chapterDomain`.  The third
summability is `Chapter01.Entry_1_4_9.leftSeries_summable`; the first two are
routine majorants (uniform product bounds times a geometric series).
-/
namespace RamanujanLostNotebook.PartII

noncomputable section

private lemma norm_q_sq_lt_one_346 (q : ℂ) (hq : ‖q‖ < 1) : ‖q^2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

/-- Summability of the first series. -/
lemma first_summable_346 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^(2*n^2+3*n+1) / qPoch q (q^2) (n+1)) := by
  have hq2 : ‖q^2‖ < 1 := norm_q_sq_lt_one_346 q hq
  have hinf : RNotes.qPochhammerInfinity q (q^2) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one q (q^2) hq hq2
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q (q^2) hq2 hinf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hgeom : Summable (fun n : ℕ => ‖q‖^n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hmajor : Summable (fun n : ℕ => C * ‖q‖^n) := hgeom.mul_left C
  refine hmajor.of_norm_bounded ?_
  intro n
  rw [div_eq_mul_inv, norm_mul, norm_pow]
  have hden : ‖(qPoch q (q^2) (n+1))⁻¹‖ ≤ C := by
    rw [qPoch_eq_finiteQPoch]
    exact hC (n+1)
  have hpow : ‖q‖^(2*n^2+3*n+1) ≤ ‖q‖^n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith [Nat.zero_le n])
  calc
    ‖q‖^(2*n^2+3*n+1) * ‖(qPoch q (q^2) (n+1))⁻¹‖
        ≤ ‖q‖^n * C :=
      mul_le_mul hpow hden (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)
    _ = C * ‖q‖^n := by ring

/-- Summability of the second series. -/
lemma second_summable_346 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (-1:ℂ)^n * qPoch q (q^2) n * q^(n^2+n)) := by
  have hq2 : ‖q^2‖ < 1 := norm_q_sq_lt_one_346 q hq
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (q^2) hq2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hgeom : Summable (fun n : ℕ => ‖q‖^n) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have hmajor : Summable (fun n : ℕ => C * ‖q‖^n) := hgeom.mul_left C
  refine hmajor.of_norm_bounded ?_
  intro n
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hpoch : ‖qPoch q (q^2) n‖ ≤ C := by
    rw [qPoch_eq_finiteQPoch]
    exact hC n
  have hpow : ‖q‖^(n^2+n) ≤ ‖q‖^n :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith [Nat.zero_le n])
  calc
    ‖qPoch q (q^2) n‖ * ‖q‖^(n^2+n)
        ≤ C * ‖q‖^n :=
      mul_le_mul hpoch hpow (pow_nonneg (norm_nonneg q) _) hC0

/-- Summability of the third series. -/
lemma third_summable_346 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^(n*(n+1)/2) / (qPoch q q n)^2) := by
  have h := RNotes.PartII.Chapter01.Entry_1_4_9.leftSeries_summable q hq
  have hfun : RNotes.PartII.Chapter01.Entry_1_4_9.leftTerm q =
      fun n : ℕ => q^(n*(n+1)/2) / (qPoch q q n)^2 := by
    funext n
    simp only [RNotes.PartII.Chapter01.Entry_1_4_9.leftTerm, qPoch_eq_finiteQPoch]
    rw [RNotesQseries.triangular]
  rw [hfun] at h
  exact h

/-- The Entry 3.4.6 identity. -/
lemma identity_346 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q^(2*n^2+3*n+1) / qPoch q (q^2) (n+1)) +
      (∑' n : ℕ, (-1:ℂ)^n * qPoch q (q^2) n * q^(n^2+n)) =
      (qPochInf (q^2) (q^2))^2 *
        (∑' n : ℕ, q^(n*(n+1)/2) / (qPoch q q n)^2) := by
  have h := RNotes.PartII.Chapter03.Entry_3_4_6.statement_of_chapterDomain hq
  have hfirst : (∑' n : ℕ, q^(2*n^2+3*n+1) / qPoch q (q^2) (n+1)) =
      RNotes.PartII.Chapter03.Entry_3_4_6.firstSeries q := by
    change (∑' n : ℕ, q^(2*n^2+3*n+1) / qPoch q (q^2) (n+1)) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_4_6.firstTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_6.firstTerm, qPoch_eq_finiteQPoch]
  have hsecond : (∑' n : ℕ, (-1:ℂ)^n * qPoch q (q^2) n * q^(n^2+n)) =
      RNotes.PartII.Chapter03.Entry_3_4_6.secondSeries q := by
    change (∑' n : ℕ, (-1:ℂ)^n * qPoch q (q^2) n * q^(n^2+n)) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_4_6.secondTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_6.secondTerm, qPoch_eq_finiteQPoch]
  have hright : (∑' n : ℕ, q^(n*(n+1)/2) / (qPoch q q n)^2) =
      RNotes.PartII.Chapter03.Entry_3_4_6.rightSeries q := by
    change (∑' n : ℕ, q^(n*(n+1)/2) / (qPoch q q n)^2) =
      ∑' n : ℕ, RNotes.PartII.Chapter03.Entry_3_4_6.rightTerm q n
    apply tsum_congr
    intro n
    simp only [RNotes.PartII.Chapter03.Entry_3_4_6.rightTerm, qPoch_eq_finiteQPoch]
    rw [RNotesQseries.triangular]
  rw [hfirst, hsecond, hright, qPochInf_eq_qPochhammerInfinity]
  exact h

end

end RamanujanLostNotebook.PartII


