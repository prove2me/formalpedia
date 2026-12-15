-- Prove2me | Definitions.hex_ca.hex_8f.Def_E128_Blowup
-- name    : E128_Blowup
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:45:37.23863+00:00
-- url     : https://prove2.me/theorems/ca8fb7f6-481b-5a0d-ab11-2eb54ef2356f
-- title:
--   Definitions from Blowup: classCard
-- statement:
--   Definitions used in the formal proof of Erdos Problem 128: `classCard`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Blowup.lean

import Mathlib
import Definitions.hex_b5.hex_5f.Def_E128_Basic

namespace Erdos128

open SimpleGraph Finset

/-- Size of the `k`-th class of a homomorphism to `C₅`. -/
noncomputable def classCard {V : Type*} {G : SimpleGraph V}
    (f : G →g cycleGraph 5) (k : Fin 5) : ℕ :=
  Nat.card {v // f v = k}

end Erdos128


