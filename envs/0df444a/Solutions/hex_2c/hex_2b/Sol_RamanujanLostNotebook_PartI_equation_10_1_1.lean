-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.equation_10_1_1
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-09T22:39:46.127205+00:00
-- url     : https://prove2.me/submissions/89d7acfc-fceb-4a8a-9cd9-7d3434c490c0

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Mathlib
import Theorems.hex_09.hex_6a.Thm_RamanujanLostNotebook_PartI_entry_3_2_2_a
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.equation_10_1_1`

Title: Rogers–Ramanujan product identity 1.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 10, Section 10.1, p. 241, eq. (10.1.1).
Follows from: `RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_G`. Same mathematics as Entry 3.2.2 (first Rogers-Ramanujan identity); `entry_3_2_2_G (q) (hq : ‖q‖ < 1)`, built on `RNotes.Upstream.rogersRamanujan_first`. The P2M bridge `entry_3_2_2_a` (statement with `rrG`) already exists. High confidence.
Difference: rnote gives the product form `G q = 1 / (poch q (q^5) * poch (q^4) (q^5))` with `G q = ∑' n, q ^ (n * n) / finiteQPochhammer q n` (node: `HasSum` of `q ^ (n ^ 2) / qPoch q q n`, and `qPochInf (q ^ 1) (q ^ 5)`).
Difference: The node adds the conjuncts `∀ n, qPoch q q n ≠ 0`, both infinite products `≠ 0` and `HasSum` (summability); rnote has only the `tsum` equation (the existing bridge `RNotes/P2M/PartI/entry_3_2_2_a.lean` proves the same platform statement from it).
Difference: rnote `poch = qPochhammerInfinity` is the platform `qPochInf` and `finiteQPochhammer q n` is `qPoch q q n` (names only).
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    (∀ n : ℕ, qPoch q q n ≠ 0) ∧
    qPochInf (q ^ 1) (q ^ 5) ≠ 0 ∧
    qPochInf (q ^ 4) (q ^ 5) ≠ 0 ∧
    HasSum (fun n : ℕ => q ^ (n ^ 2) / qPoch q q n)
      (1 / (qPochInf (q ^ 1) (q ^ 5) *
        qPochInf (q ^ 4) (q ^ 5))) := by
  obtain ⟨hs, hprod, _hm1, _hm4, hfinite, hid⟩ :=
    entry_3_2_2_a q hq
  have h1 : qPochInf (q ^ 1) (q ^ 5) ≠ 0 :=
    (mul_ne_zero_iff.mp hprod).1
  have h4 : qPochInf (q ^ 4) (q ^ 5) ≠ 0 :=
    (mul_ne_zero_iff.mp hprod).2
  refine ⟨hfinite, h1, h4, ?_⟩
  have hsum : (∑' n : ℕ, q ^ (n ^ 2) / qPoch q q n) =
      1 / (qPochInf (q ^ 1) (q ^ 5) *
        qPochInf (q ^ 4) (q ^ 5)) := by
    calc
      (∑' n : ℕ, q ^ (n ^ 2) / qPoch q q n) =
          rrG q := by
        unfold rrG
        rfl
      _ = _ := hid
  exact hsum ▸ hs.hasSum
