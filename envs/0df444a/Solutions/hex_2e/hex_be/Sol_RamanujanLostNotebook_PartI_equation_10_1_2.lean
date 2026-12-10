-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_10_1_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:33.283166+00:00
-- url     : https://prove2.me/submissions/7e40656a-2fc7-43ea-a68d-d3d317f439fa

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Theorems.hex_22.hex_07.Thm_RamanujanLostNotebook_PartI_entry_3_2_2_b
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_10_1_2`

Title: Rogers–Ramanujan product identity 2.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.1, p. 241, eq. (10.1.2).
Follows from: `RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_H`. Same mathematics as Entry 3.2.2 (second Rogers-Ramanujan identity); `entry_3_2_2_H (q) (hq : ‖q‖ < 1)`, built on `RNotes.Upstream.rogersRamanujan_second`. The P2M bridge `entry_3_2_2_b` already exists. High confidence.
Difference: rnote gives `H q = 1 / (poch (q^2) (q^5) * poch (q^3) (q^5))` with `H q = ∑' n, q ^ (n * (n + 1)) / finiteQPochhammer q n` (node: `HasSum` of `q ^ (n ^ 2 + n) / qPoch q q n`).
Difference: The node adds the conjuncts `∀ n, qPoch q q n ≠ 0`, both infinite products `≠ 0` and `HasSum` (summability); rnote has only the `tsum` equation (the existing bridge `RNotes/P2M/PartI/entry_3_2_2_b.lean` proves the same platform statement from it).
Difference: rnote `poch = qPochhammerInfinity` is the platform `qPochInf` and `finiteQPochhammer q n` is `qPoch q q n` (names only).
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q n ≠ 0) ∧
    qPochInf (q ^ 2) (q ^ 5) ≠ 0 ∧
    qPochInf (q ^ 3) (q ^ 5) ≠ 0 ∧
    HasSum (fun n : ℕ => q ^ (n ^ 2 + n) / qPoch q q n)
      (1 / (qPochInf (q ^ 2) (q ^ 5) *
        qPochInf (q ^ 3) (q ^ 5))) := by
  obtain ⟨hs, hp, _, _, hden, hval⟩ :=
    entry_3_2_2_b q hq
  refine ⟨hden, ?_, ?_, ?_⟩
  · exact (mul_ne_zero_iff.mp hp).1
  · exact (mul_ne_zero_iff.mp hp).2
  · exact hval ▸ hs.hasSum
