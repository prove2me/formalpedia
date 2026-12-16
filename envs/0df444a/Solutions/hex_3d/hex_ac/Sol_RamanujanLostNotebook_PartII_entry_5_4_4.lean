-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_5_4_4
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:31:43.438608+00:00
-- url     : https://prove2.me/submissions/54b63ea6-9bcf-4b9d-98e6-721f6c318670

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_2d.hex_23.Def_RNotes_P2M_PartII_entry_3_4_5_aux
import Definitions.hex_6a.hex_a5.Def_RNotes_PartII_Chapter05_Entry_5_4_4
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_5_4_4`

Title: Laurent partial theta identity.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 5, Entry 5.4.4, p. 110, eq. (5.4.7).
Follows from: `RNotes.PartII.Chapter05.Entry_5_4_4.identity`. rnote's `Entry_5_4_4.identity` (sourceDomain: a <> 0, norm q < 1) states (1 + a^-1) * leftSeries a q = rightSeries a q with leftTerm = (aq;q^2)_n (q/a;q^2)_n/(-q;q)_(2n+1) * q^n and rightTerm = (-1)^n (a^n + a^(-(n+1))) q^(n^2+n): the node's terms. Summability of both: `Entry_5_4_4.leftTerm_summable` and `Entry_5_4_4.rightTerm_summable`. The node's two conjuncts are leftTerm_summable and
(rightTerm_summable.hasSum with identity rewritten).
Difference: rnote states a tsum equality; the node states HasSum of the right series to (1+a^-1) times the tsum of the left series (immediate from rightTerm_summable and identity).
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q a : ℂ) (hq : ‖q‖ < 1) (ha : a ≠ 0) :
    Summable (fun n : ℕ => qPoch (a * q) (q ^ 2) n * qPoch (q / a) (q ^ 2) n /
        qPoch (-q) q (2 * n + 1) * q ^ n) ∧
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * (a ^ n + (a⁻¹) ^ (n + 1)) * q ^ (n ^ 2 + n))
      ((1 + a⁻¹) * ∑' n : ℕ, qPoch (a * q) (q ^ 2) n * qPoch (q / a) (q ^ 2) n /
        qPoch (-q) q (2 * n + 1) * q ^ n) := by
  have htermL : (fun n : ℕ => qPoch (a * q) (q ^ 2) n * qPoch (q / a) (q ^ 2) n /
      qPoch (-q) q (2 * n + 1) * q ^ n)
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_4_4.leftTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_4_4.leftTerm
    simp only [qPoch_eq_finiteQPoch]
  have htermR : (fun n : ℕ => (-1 : ℂ) ^ n * (a ^ n + (a⁻¹) ^ (n + 1)) * q ^ (n ^ 2 + n))
      = fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_4_4.rightTerm a q n := by
    funext n
    unfold RNotes.PartII.Chapter05.Entry_5_4_4.rightTerm
    rfl
  have hsumL : Summable (fun n : ℕ => qPoch (a * q) (q ^ 2) n * qPoch (q / a) (q ^ 2) n /
      qPoch (-q) q (2 * n + 1) * q ^ n) := by
    rw [htermL]
    exact RNotes.PartII.Chapter05.Entry_5_4_4.leftTerm_summable a q ⟨ha, hq⟩
  have hsumR := RNotes.PartII.Chapter05.Entry_5_4_4.rightTerm_summable a q ⟨ha, hq⟩
  have hval : HasSum (fun n : ℕ => (-1 : ℂ) ^ n * (a ^ n + (a⁻¹) ^ (n + 1)) * q ^ (n ^ 2 + n))
      ((1 + a⁻¹) * ∑' n : ℕ, qPoch (a * q) (q ^ 2) n * qPoch (q / a) (q ^ 2) n /
        qPoch (-q) q (2 * n + 1) * q ^ n) := by
    rw [htermR, htermL]
    change HasSum (fun n : ℕ => RNotes.PartII.Chapter05.Entry_5_4_4.rightTerm a q n)
      ((1 + a⁻¹) * RNotes.PartII.Chapter05.Entry_5_4_4.leftSeries a q)
    rw [RNotes.PartII.Chapter05.Entry_5_4_4.identity a q ⟨ha, hq⟩]
    exact hsumR.hasSum
  exact ⟨hsumL, hval⟩
