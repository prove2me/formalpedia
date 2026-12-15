-- Prove2me | Definitions.hex_24.hex_2e.Def_E307_Basic
-- name    : E307_Basic
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:53:50.831797+00:00
-- url     : https://prove2.me/theorems/242e4bd6-f43c-5f92-9c41-3460dda287a1
-- title:
--   Definitions from Basic: num
-- statement:
--   Definitions used in the formal proof of Erdos Problem 307: `num`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem307/Erdos307/Basic.lean

import Mathlib

namespace Erdos307

open Finset

/-- The numerator of `∑_{s∈S} 1/s` over the denominator `∏ S`. -/
def num (S : Finset ℕ) : ℕ := ∑ s ∈ S, ∏ t ∈ S.erase s, t

end Erdos307


