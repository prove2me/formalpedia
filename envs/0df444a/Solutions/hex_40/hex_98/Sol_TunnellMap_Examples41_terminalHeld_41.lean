-- Prove2me | solution 1 for TunnellMap.Examples41.terminalHeld_41
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T08:31:04.658603+00:00
-- url     : https://prove2.me/submissions/e8b79fe8-57de-40f1-81b8-8c837e344e70

import Definitions.hex_f9.hex_71.Def_TunnellMap_N41Trace
import Definitions.hex_7a.hex_49.Def_TunnellMap_N41Matching
import Theorems.hex_33.hex_11.Thm_TunnellMap_Examples41_fuelSuffices_41
import Theorems.hex_9d.hex_c3.Thm_TunnellMap_RecordDA_terminalRunK_eq


set_option autoImplicit true
open TunnellMap
open TunnellMap.Examples41
open RecordDA BlockGen
set_option maxRecDepth 4000000
set_option maxHeartbeats 2000000
namespace TunnellMap.Examples41
theorem _root_.solution :
    (terminalRunExec (framesExec squarefree41)).held ⟨-4, -3, 0⟩ =
        some (s1, ⟨key41 5 1 (-1) (-1), ⟨-4, -3, 0⟩, -1⟩) ∧
      (terminalRunExec (framesExec squarefree41)).held ⟨-4, 3, 0⟩ =
        some (s2, ⟨key41 20 1 (-4) 1, ⟨-4, 3, 0⟩, -1⟩) ∧
      (terminalRunExec (framesExec squarefree41)).held ⟨0, -3, -4⟩ =
        some (s4, ⟨key41 5 1 (-1) 1, ⟨0, -3, -4⟩, 1⟩) ∧
      (terminalRunExec (framesExec squarefree41)).held ⟨0, -3, 4⟩ =
        some (s3, ⟨key41 5 1 (-1) (-1), ⟨0, -3, 4⟩, 1⟩) := by
  rw [← terminalRunK_eq (by norm_num) squarefree41 8 fuelSuffices_41]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
end TunnellMap.Examples41
