-- Prove2me | solution 2 for RamanujanLostNotebook.PartI.lemma_6_4_1_i
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-11T15:42:25.943868+00:00
-- url     : https://prove2.me/submissions/d1b573d5-a16f-43f7-8c9f-aa1f694442ab

import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Theorems.hex_0a.hex_9c.Thm_RamanujanLostNotebook_PartI_lemma_6_2_2_i
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_6_4_1_i`

Title: q-difference relation i.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Lemma 6.4.1, p. 160, eq. (i).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Summable (ch6Term a b l q) ∧
    ch6P a b l q = ch6P (a * q) b (l * q) q + (a * q + l * q) * ch6P (a * q) (b * q) (l * q ^ 2) q := by
  exact lemma_6_2_2_i a b l q hq hb
