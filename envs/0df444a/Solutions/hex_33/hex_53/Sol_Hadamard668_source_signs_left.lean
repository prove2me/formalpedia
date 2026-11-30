-- Prove2me | solution 1 for Hadamard668.source_signs_left
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:12:49.935265+00:00
-- url     : https://prove2.me/submissions/eaa91742-b7c7-4072-8c05-9c23cd1eb75d

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_e2.hex_ca.Thm_Hadamard668_signs_of_all

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {a : Nat} (ha : a < 4) :
    ∀ x ∈ leftRowList a, x = -1 ∨ x = 1 := by
  have h : (leftRowList a).all signOK = true := by
    interval_cases a <;> decide
  exact signs_of_all h
end Hadamard668
