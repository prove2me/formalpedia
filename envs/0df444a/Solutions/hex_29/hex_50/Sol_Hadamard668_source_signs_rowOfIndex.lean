-- Prove2me | solution 1 for Hadamard668.source_signs_rowOfIndex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:32:36.758047+00:00
-- url     : https://prove2.me/submissions/21178ac0-1fc1-452a-8767-83564e05a541

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_15.hex_4d.Thm_Hadamard668_source_signs_top
import Theorems.hex_4b.hex_32.Thm_Hadamard668_source_signs_core
import Theorems.hex_9c.hex_0c.Thm_Hadamard668_row_core_bounds

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {r : Nat} (hr : r < 668) :
    ∀ x ∈ rowOfIndex r, x = -1 ∨ x = 1 := by
  by_cases htop : r < 4
  · simpa [rowOfIndex, htop] using source_signs_top htop
  · have hb := row_core_bounds (by omega) hr
    simpa [rowOfIndex, htop] using source_signs_core hb.1
end Hadamard668
