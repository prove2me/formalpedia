-- Prove2me | Definitions.hex_7b.hex_36.Def_KL_Basic
-- name    : KL_Basic
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:17:50.124625+00:00
-- url     : https://prove2.me/theorems/7b362263-69c1-57c3-9cd0-a79b01aa46d0
-- title:
--   Definitions from Basic: kloosterman
-- statement:
--   Definitions used in the formal proof of Kloosterman sums: `kloosterman`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Kloosterman/Kloosterman/Basic.lean

import Mathlib

open Finset

namespace Kloosterman

variable {q : ℕ} [NeZero q]

/-- The Kloosterman sum `K(a, b; q) = ∑_{x ∈ (ℤ/q)ˣ} e((a x + b x⁻¹)/q)`. -/
noncomputable def kloosterman (a b : ZMod q) : ℂ :=
  ∑ x : (ZMod q)ˣ, ZMod.stdAddChar (a * (x : ZMod q) + b * ((x⁻¹ : (ZMod q)ˣ) : ZMod q))

end Kloosterman


