-- Prove2me | Definitions.hex_ea.hex_12.Def_RNotes_P2M_PartI_lemma_6_4_1_i
-- name    : RNotes_P2M_PartI_lemma_6_4_1_i
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:03:10.121116+00:00
-- url     : https://prove2.me/theorems/ea12c620-74f0-5d2f-b417-cab0e87303e7
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_6_4_1_i
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_6_4_1_i` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_6_4_1_i of the rnote repository at d8d674d3.

import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_da.hex_eb.Def_RNotes_P2M_PartI_lemma_6_2_2_i
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_6_4_1_i`

Title: q-difference relation i.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Lemma 6.4.1, p. 160, eq. (i).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
theorem lemma_6_4_1_i (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Summable (ch6Term a b l q) ∧
    ch6P a b l q = ch6P (a * q) b (l * q) q + (a * q + l * q) * ch6P (a * q) (b * q) (l * q ^ 2) q := by
  exact lemma_6_2_2_i a b l q hq hb
end RamanujanLostNotebook.PartI


