-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_1_7_13
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:30:17.168915+00:00
-- url     : https://prove2.me/submissions/db61aa98-9733-42f7-aab5-f8297f122dda

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_14.hex_22.Def_RamanujanLostNotebook_PartII_shared_thetaPhi
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_1_7_13`

Title: Phi quotient from a square-exponent series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 1, Entry 1.7.13, p. 37, unnumbered display.
Follows from: `RNotes.PartII.Chapter01.Entry_1_7_13.identity`. `Entry_1_7_13.identity`: leftSeries q = phiNeg(q^2)/phiNeg q on ‖q‖<1; `leftTerm_summable` gives summability.
Difference: phiNeg vs platform `thetaPhi (-(q^2))`, `thetaPhi (-q)` translation as in Entry 1.7.4.
Difference: Platform `qPoch`/`qPochInf` are the same products as rnote's `finiteQPoch` (product over range n of 1 - a*q^k) and `qPochhammerInfinity` (tprod of the same factors); a unit-level translation only.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n ^ 2) / qPoch q q (2 * n + 1)) ∧
    (∑' n : ℕ, qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n ^ 2) / qPoch q q (2 * n + 1)) =
      thetaPhi (-(q ^ 2)) / thetaPhi (-q) := by
  have hterm : (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n ^ 2) / qPoch q q (2 * n + 1))
      = fun n : ℕ => RNotes.PartII.Chapter01.Entry_1_7_13.leftTerm q n := by
    funext n
    unfold RNotes.PartII.Chapter01.Entry_1_7_13.leftTerm
    simp only [qPoch_eq_finiteQPoch]
  have hsum : Summable (fun n : ℕ =>
      qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n ^ 2) / qPoch q q (2 * n + 1)) := by
    rw [hterm]
    exact RNotes.PartII.Chapter01.Entry_1_7_13.leftTerm_summable q hq
  have hval : (∑' n : ℕ, qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n ^ 2) / qPoch q q (2 * n + 1))
      = thetaPhi (-(q ^ 2)) / thetaPhi (-q) := by
    rw [hterm]
    change RNotes.PartII.Chapter01.Entry_1_7_13.leftSeries q =
      thetaPhi (-(q ^ 2)) / thetaPhi (-q)
    rw [RNotes.PartII.Chapter01.Entry_1_7_13.identity q hq]
    simp only [RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg,
      ← thetaPhi_eq_ramanujanTheta]
  exact ⟨hsum, hval⟩
