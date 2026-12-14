-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_6_5_2
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-14T06:34:30.377963+00:00
-- url     : https://prove2.me/submissions/5dea3f22-189f-4760-858d-96eedd829188

import Definitions.hex_bc.hex_9b.Def_RNotes_P2M_PartI_entry_6_5_2_aux
import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_6_5_2`

Title: The k=2 transformation on the whole q-disk.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Entry 6.5.2, p. 163, unnumbered.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ z : ℂ,
      ch6HasCF true 1 (fun n => 2 + q ^ n) (fun _ => 1) z ∧
      ch6HasCF true 1 (fun n => q ^ n) (fun n => if n = 0 then 2 else 2 + q ^ n) z := by
  exact e652_F10 q hq (e652_NV q hq)
