-- Prove2me | solution 1 for RamanujanLostNotebook.PartII.entry_2_2_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:34:13.609493+00:00
-- url     : https://prove2.me/submissions/5f42002a-09b5-4668-961e-0a39c501d029

import Definitions.hex_b6.hex_a7.Def_RamanujanLostNotebook_PartII_shared_qPoch
import Definitions.hex_c5.hex_fc.Def_RNotes_PartII_Chapter02_Entry_2_2_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartII.entry_2_2_2`

Title: A linear series transformed to a square-exponent series.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part II, Springer 2009, Chapter 2, Entry 2.2.2, p. 46.
Follows from: `RNotes.PartII.Chapter02.Entry_2_2_2.identity`. rnote proves the equality of the two tsums for norm q < 1, and exports summability of both series (sourceTerms_summable).
Difference: Node uses qPoch; rnote uses its finite q-Pochhammer function, which is the same product.
Difference: The node packages the equality as HasSum for a common value; this follows from sourceTerms_summable plus the equality via Summable.hasSum.
-/
namespace RamanujanLostNotebook.PartII
end RamanujanLostNotebook.PartII

open RamanujanLostNotebook.PartII
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ s : ℂ,
      HasSum (fun n : ℕ => qPoch (-(q ^ 2)) (q ^ 2) n * q ^ (n + 1) /
        qPoch q (q ^ 2) (n + 1)) s ∧
      HasSum (fun n : ℕ => qPoch (-q) (q ^ 2) n * q ^ ((n + 1) ^ 2) /
        (qPoch q (q ^ 2) (n + 1)) ^ 2) s := by
  have hq' : RNotes.PartII.Chapter02.Entry_2_2_2.chapterDomain q := hq
  obtain ⟨hsumL, hsumR⟩ :=
    RNotes.PartII.Chapter02.Entry_2_2_2.sourceTerms_summable q hq'
  have hqPoch : ∀ (a b : ℂ) (n : ℕ),
      qPoch a b n = RNotes.Upstream.finiteQPoch a b n := by
    intro a b n
    rw [qPoch, RNotes.finiteQPoch_eq_prod_range]
  refine ⟨RNotes.PartII.Chapter02.Entry_2_2_2.leftSeries q, ?_, ?_⟩
  · have h := hsumL.hasSum
    rw [RNotes.PartII.Chapter02.Entry_2_2_2.leftSeries]
    convert h using 1
    · ext n
      simp [RNotes.PartII.Chapter02.Entry_2_2_2.leftTerm, hqPoch]
  · have h := hsumR.hasSum
    have hid := RNotes.PartII.Chapter02.Entry_2_2_2.identity q hq'
    rw [hid]
    rw [RNotes.PartII.Chapter02.Entry_2_2_2.rightSeries]
    convert h using 1
    · ext n
      simp [RNotes.PartII.Chapter02.Entry_2_2_2.rightTerm, hqPoch]
