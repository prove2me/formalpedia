-- Prove2me | Definitions.hex_06.hex_4f.Def_E488_Smooth
-- name    : E488_Smooth
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:37:10.598168+00:00
-- url     : https://prove2.me/theorems/064f3eb8-613a-5be8-8698-b476ce360594
-- title:
--   Definitions from Smooth: Psi, S
-- statement:
--   Definitions used in the formal proof of Erdos Problem 488: `Psi`, `S`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem488/Erdos488/Smooth.lean

import Mathlib

open Finset Filter Topology

open scoped Classical

namespace Erdos488

/-- The 61-smooth numbers. -/
abbrev S : Set ℕ := Nat.smoothNumbers 62

/-- `Psi x` is the number of 61-smooth integers in `[1, x]`. -/
noncomputable def Psi (x : ℕ) : ℕ := #{u ∈ Icc 1 x | u ∈ S}

end Erdos488


