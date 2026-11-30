-- Prove2me | solution 1 for Hadamard668.source_signs_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:12:32.732825+00:00
-- url     : https://prove2.me/submissions/5c0c7993-3836-4a27-85e3-8f9c19695043

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_e2.hex_ca.Thm_Hadamard668_signs_of_all

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {t : Nat} (ht : t < 4) :
    ∀ x ∈ topRowList t, x = -1 ∨ x = 1 := by
  have h : (topRowList t).all signOK = true := by
    interval_cases t <;> decide
  exact signs_of_all h
end Hadamard668
