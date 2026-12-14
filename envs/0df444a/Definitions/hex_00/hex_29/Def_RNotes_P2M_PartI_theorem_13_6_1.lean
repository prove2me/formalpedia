-- Prove2me | Definitions.hex_00.hex_29.Def_RNotes_P2M_PartI_theorem_13_6_1
-- name    : RNotes_P2M_PartI_theorem_13_6_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:36:41.584527+00:00
-- url     : https://prove2.me/theorems/0029dd3d-236b-54fa-b403-bc022a8707c2
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_6_1
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_6_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_6_1 of the rnote repository at d8d674d3.

import Definitions.hex_96.hex_52.Def_RamanujanLostNotebook_PartI_ch13_ch13KInf
import Definitions.hex_4e.hex_37.Def_RamanujanLostNotebook_PartI_ch13_ch13KInfRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_03.hex_51.Def_RNotes_P2M_PartI_theorem_13_6_1_aux_r3
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_6_1`

Title: Sharper K-infinity zero bracket.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.6.1, p. 295, eq. (13.6.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
theorem theorem_13_6_1 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (N : ℕ) (hN : 0 < N) :
    -(q ^ (2 * N))⁻¹ < ch13KInfRoot q N ∧
    ch13KInfRoot q N < -(q ^ (2 * N - 1))⁻¹ ∧
    ch13KInf (q : ℂ) (ch13KInfRoot q N : ℂ) = 0 := by
  exact theorem_13_6_1_core q hq0 hq1 N hN
end RamanujanLostNotebook.PartI


