-- Prove2me | Definitions.hex_4b.hex_42.Def_RNotes_PartII_Chapter04_Entry_4_2_6
-- name    : RNotes_PartII_Chapter04_Entry_4_2_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T15:28:50.020777+00:00
-- url     : https://prove2.me/theorems/4b42fdcf-ae99-52ee-a92d-ac59e68cdd61
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_6
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 10 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_6 of the rnote repository at 1c2af71d.

import Definitions.hex_92.hex_0e.Def_RNotes_PartII_Chapter01_Entry_1_7_10

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 4.2.6

Entry 4.2.6, notebook page 41 and printed pages 84--85, states

    1 / psi(q) = sum n>=0,
      (-1)^n (q;q^2)_n q^(n^2) / (q^2;q^2)_n^2.

The source explicitly points back to Entry 1.7.10, which prints the same
series in the opposite orientation.  We register the later source item as a
separate theorem while reusing that completed analytic proof.  The source also
derives the formula from Watson's transformation and notes an alternative
limit of (1.2.9); neither derivation changes the mathematical statement.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_6

open RNotes

/-- The chapter-wide convergence disk. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand printed on the right of Entry 4.2.6.  The denominator is the
square of the length-`n` product, not the length-`2n` product. -/
noncomputable def rightTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * Upstream.finiteQPoch q (q ^ 2) n * q ^ (n ^ 2) /
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ^ 2

/-- The unilateral series in Entry 4.2.6. -/
noncomputable def rightSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm q n

/-- Entry 4.2.6 in its printed orientation. -/
noncomputable def statement (q : ℂ) : Prop :=
  1 / Chapter01.Entry_1_6_6.psi q = rightSeries q

theorem rightTerm_eq_entry1710 (q : ℂ) (n : ℕ) :
    rightTerm q n = Chapter01.Entry_1_7_10.leftTerm q n :=
  rfl

theorem rightSeries_eq_entry1710 (q : ℂ) :
    rightSeries q = Chapter01.Entry_1_7_10.leftSeries q := by
  exact tsum_congr (rightTerm_eq_entry1710 q)

/-- The disk condition excludes every finite denominator printed in the
source series. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    ∀ n : ℕ, Upstream.finiteQPoch (q ^ 2) (q ^ 2) n ≠ 0 := by
  exact finiteEulerPochhammer_ne_zero (q ^ 2)
    (Chapter01.Entry_1_7_10.norm_sq_lt_one q hq)

/-- The reciprocal of `psi` in the printed formula has its ordinary complex
meaning throughout the source disk. -/
theorem psi_ne_zero (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_6_6.psi q ≠ 0 := by
  rw [Chapter01.Entry_1_6_6.psi_eq_gaussProduct q hq]
  exact mul_ne_zero
    (eulerPochhammerInfinity_ne_zero (q ^ 2)
      (Chapter01.Entry_1_7_10.norm_sq_lt_one q hq))
    (qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq)

/-- The later entry is exactly Entry 1.7.10 with the equality reversed. -/
theorem statement_iff_entry1710 (q : ℂ) :
    statement q ↔ Chapter01.Entry_1_7_10.statement q := by
  rw [statement, Chapter01.Entry_1_7_10.statement,
    rightSeries_eq_entry1710]
  exact eq_comm

/-- Entry 4.2.6 on the source convergence disk. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  rw [statement_iff_entry1710]
  exact Chapter01.Entry_1_7_10.identity q hq

end RNotes.PartII.Chapter04.Entry_4_2_6


