-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_1_2_1_p01
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:11:28.702129+00:00
-- url     : https://prove2.me/submissions/132b66f6-fdfe-4781-8af7-36fece3c9d47

import Definitions.hex_84.hex_1c.Def_RamanujanLostNotebook_PartI_shared_eulerF
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_18.hex_45.Def_RamanujanLostNotebook_PartI_shared_ramanujanTheta
import Definitions.hex_0c.hex_f9.Def_RNotes_PartI_Chapter01_Entry_1_2_1
import Definitions.hex_ef.hex_84.Def_RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_1_2_1_p01`

Title: Quintuple product on the regular locus.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 1, Entry 1.2.1, p. 14, eq. (1.2.6).
Follows from: rnote theorem `RNotes.PartI.Chapter01.Entry_1_2_1.regularLocus` (statement def `RNotes.PartI.Chapter01.Entry_1_2_1.regularLocusStatement`, with `lhs`, `numerator`, `denominator`, `sourceDomain` in the same namespace); re-exported as `RNotes.PartI.Chapter01.Entry_1_2_1_Proof.regularEntry`; statement: none in `RNotes/PartI/Chapter01/Statements.lean` (source locators only).
Difference: the imported module `RNotes.PartI.Chapter01.Entry_1_2_1` contains only the statement definitions and the x = 1 domain-defect lemmas; `regularLocus` and `crossMultiplied` live in `RNotes.PartI.Chapter01.Entry_1_2_1_Quintuple` (same namespace), so the proof needs that import (or `Entry_1_2_1_Proof`).
Difference: rnote's `regularLocusStatement` is a conjunction `denominator ≠ 0 ∧ lhs = numerator / denominator`; the node needs only the second conjunct and takes `hden1` (denominator ≠ 0) as hypothesis, as `regularLocus` does.
Difference: the printed domain alone does not guarantee a nonzero denominator (`Entry_1_2_1.sourceDomain_allows_zero_denominator`); the node's `hden1` handles this.
Difference: platform `ramanujanTheta` and `eulerF` (= `qPochInf q q`) versus rnote `RNotes.ramanujanTheta` (tsum of `ramanujanThetaTerm` with `thetaForwardExponent`/`thetaBackwardExponent`) and `RNotes.eulerFunction` (= `qPochhammerInfinity q q`); after unfolding they are the same bilateral series and the same product.
Difference: theta arguments are written like `(-(l ^ 2)) * (x ^ 3)` in the node and `-(lambda ^ 2 * x ^ 3)` in rnote (equal by `ring`/`neg_mul`).
-/
namespace RamanujanLostNotebook.PartI

private theorem entry1_2_1_p01_theta (a b : ℂ) :
    ramanujanTheta a b = RNotes.ramanujanTheta a b := rfl

private theorem entry1_2_1_p01_euler (q : ℂ) :
    eulerF q = RNotes.eulerFunction q := rfl

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (l x : ℂ) (h : ‖l * x ^ 3‖ < 1) (hden1 : (ramanujanTheta ((-x)) (((-l) * (x ^ 2)))) ≠ 0) :
    ((ramanujanTheta (((-(l ^ 2)) * (x ^ 3))) (((-l) * (x ^ 6)))) + (x * (ramanujanTheta ((-l)) (((-(l ^ 2)) * (x ^ 9)))))) = (((ramanujanTheta ((-(x ^ 2))) (((-l) * x))) * (eulerF ((l * (x ^ 3))))) / (ramanujanTheta ((-x)) (((-l) * (x ^ 2))))) := by
  have hd : RNotes.PartI.Chapter01.Entry_1_2_1.denominator l x ≠ 0 := by
    simpa only [entry1_2_1_p01_theta,
      RNotes.PartI.Chapter01.Entry_1_2_1.denominator, neg_mul] using hden1
  have hr :=
    RNotes.PartI.Chapter01.Entry_1_2_1.regularLocus l x h hd
  simpa only [entry1_2_1_p01_theta, entry1_2_1_p01_euler,
    RNotes.PartI.Chapter01.Entry_1_2_1.lhs,
    RNotes.PartI.Chapter01.Entry_1_2_1.numerator,
    RNotes.PartI.Chapter01.Entry_1_2_1.denominator, neg_mul] using hr.2
