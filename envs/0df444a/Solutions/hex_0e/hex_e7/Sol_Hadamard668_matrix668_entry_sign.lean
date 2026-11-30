-- Prove2me | solution 1 for Hadamard668.matrix668_entry_sign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:40:35.174597+00:00
-- url     : https://prove2.me/submissions/28f3107a-e544-494b-8f70-4c8fdb2006d9

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_fe.hex_98.Thm_Hadamard668_rowOfIndex_length
import Theorems.hex_29.hex_50.Thm_Hadamard668_source_signs_rowOfIndex

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution (r c : Fin 668) :
    matrix668 r c = -1 ∨ matrix668 r c = 1 := by
  have hrow := rowOfIndex_length r.isLt
  have hc : c.1 < (rowOfIndex r.1).length := by
    rw [hrow]
    exact c.isLt
  have hmem : (rowOfIndex r.1)[c.1]'hc ∈ rowOfIndex r.1 :=
    List.getElem_mem hc
  have hs := source_signs_rowOfIndex r.isLt _ hmem
  change (rowOfIndex r.1)[c.1]! = -1 ∨ (rowOfIndex r.1)[c.1]! = 1
  rw [getElem!_pos (rowOfIndex r.1) c.1 hc]
  exact hs
end Hadamard668
