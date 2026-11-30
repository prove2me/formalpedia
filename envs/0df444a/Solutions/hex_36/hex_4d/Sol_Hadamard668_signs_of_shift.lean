-- Prove2me | solution 1 for Hadamard668.signs_of_shift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:18:52.617489+00:00
-- url     : https://prove2.me/submissions/8c895de0-fb09-4710-991d-9161d14b4487

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
import Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
import Theorems.hex_73.hex_53.Thm_Hadamard668_signs_of_rotate

set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
open Hadamard668
namespace Hadamard668
theorem _root_.solution {xs : List ℤ}
    (h : ∀ x ∈ xs, x = -1 ∨ x = 1) (right : Bool) (k : Nat) :
    ∀ x ∈ shiftList right k xs, x = -1 ∨ x = 1 := by
  cases right
  · simpa [shiftList] using signs_of_rotate h k
  · simpa [shiftList] using signs_of_rotate h (xs.length - k)
end Hadamard668
