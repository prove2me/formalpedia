-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_3_3_1_a
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:13:44.393602+00:00
-- url     : https://prove2.me/submissions/06865124-67d6-43fb-81f7-960c6f6f576c

import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_0d.hex_01.Def_RNotes_P2M_PartI_cubic_cf_dissection_r3
import Theorems.hex_90.hex_a8.Thm_RamanujanLostNotebook_PartI_entry_3_3_1_a
import Definitions.hex_a3.hex_f3.Def_RNotes_P2M_PartI_cubic_cf_H_r2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_3_3_1_a`

Title: Cubic modular relation a.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Theorem 3.3.1, p. 95, eq. (3.3.3).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (r : ℂ) (hr : ‖r‖ < 1) :
    (ch03CubicConverges r) ∧
    (ch03CubicConverges (-r)) ∧
    (ch03Cubic r + ch03Cubic (-r) + 2 * ch03Cubic (-r) ^ 2 * ch03Cubic r ^ 2 = 0) := by
  have hconv : ch03CubicConverges r := (entry_3_3_1_a r hr).1
  have hconv' : ch03CubicConverges (-r) :=
    (entry_3_3_1_a (-r) (by simpa using hr)).1
  have hrel := cubic_sign_relation r hr
  refine ⟨hconv, hconv', ?_⟩
  linear_combination hrel
