-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_9_2_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:57:08.09408+00:00
-- url     : https://prove2.me/submissions/9dcc049d-1687-4f91-89f6-4a938b39062d

import Definitions.hex_19.hex_2f.Def_RamanujanLostNotebook_PartI_ch09_ch09Phi
import Definitions.hex_a6.hex_e0.Def_RamanujanLostNotebook_PartI_ch09_ch09PhiTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_4b.hex_bd.Def_RNotes_PartI_Chapter09_Entry_9_2_1
import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_2_1`

Title: Recurrence for the distinct-part generating series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.2.1, p. 224, eq. (9.2.2).
Follows from: `RNotes.PartI.Chapter09.Entry_9_2_1.identity` (hypotheses `printedDomain q`, i.e. `‖q‖ < 1`, and `DenominatorAdmissible b q`), whose conclusion is the statement def `RNotes.PartI.Chapter09.Entry_9_2_1.literalStatement a b q`; the two Summable conjuncts are `RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm_summable b q a` and `phiTerm_summable b q (a * q)` (these need only `‖q‖ < 1`). Chapter 9 has no statement defs in Statements.lean (it is only a page
locator).
Difference: rnote `phi b q a` and `phiTerm b q a n` take arguments in the order (b, q, a); platform `ch09Phi q b a` and `ch09PhiTerm q b a n` take (q, b, a); the formulas are the same.
Difference: rnote `DenominatorAdmissible b q` is `∀ n, finiteQPoch (b * q) q n ≠ 0`, the same as the stub's `hden` up to the q-Pochhammer definition.
Difference: the stub adds two Summable conjuncts that rnote proves as separate lemmas (above).
Difference: platform `qPoch a q n` is `∏ k ∈ Finset.range n, (1 - a * q ^ k)`; rnote uses `RNotes.Upstream.finiteQPoch` (an alias of the external q-series package's `qPoch`, whose source was not read); they agree by induction on `n` using `RNotes.Upstream.finiteQPoch_zero` and `RNotes.Upstream.finiteQPoch_succ` (same value 1 at 0 and same factor `1 - a * q ^ n`).
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (a b : ℂ) (hq : ‖q‖ < 1) (hden : ∀ n : ℕ, qPoch (b * q) q n ≠ 0) :
    Summable (ch09PhiTerm q b a) ∧
    Summable (ch09PhiTerm q b (a * q)) ∧
    (ch09Phi q b a) = ((((b + (a * q)) * (ch09Phi q b (a * q))) + 1) - b) := by
  have hp (z t : ℂ) (n : ℕ) :
      qPoch z t n = RNotes.Upstream.finiteQPoch z t n :=
    (RNotes.finiteQPoch_eq_prod_range z t n).symm
  have hterm (z : ℂ) :
      ch09PhiTerm q b z = RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm b q z := by
    funext n
    unfold ch09PhiTerm RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm
    rw [hp]
  have hphi (z : ℂ) :
      ch09Phi q b z = RNotes.PartI.Chapter09.Entry_9_2_1.phi b q z := by
    unfold ch09Phi RNotes.PartI.Chapter09.Entry_9_2_1.phi
    exact tsum_congr (fun n => congrFun (hterm z) n)
  have hq' : RNotes.PartI.Chapter09.Entry_9_2_1.printedDomain q := hq
  have hd' : RNotes.PartI.Chapter09.Entry_9_2_1.DenominatorAdmissible b q := by
    intro n
    rw [← hp (b * q) q n]
    exact hden n
  refine ⟨?_, ?_, ?_⟩
  · rw [hterm a]
    exact RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm_summable b q a hq'
  · rw [hterm (a * q)]
    exact RNotes.PartI.Chapter09.Entry_9_2_1.phiTerm_summable b q (a * q) hq'
  · rw [hphi a, hphi (a * q)]
    exact RNotes.PartI.Chapter09.Entry_9_2_1.identity a b q hq' hd'
