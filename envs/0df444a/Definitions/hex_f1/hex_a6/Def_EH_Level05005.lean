-- Prove2me | Definitions.hex_f1.hex_a6.Def_EH_Level05005
-- name    : EH_Level05005
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:20:30.007835+00:00
-- url     : https://prove2.me/theorems/f1a696d3-445e-5eb1-8f16-577d98608c7a
-- title:
--   Definitions from Level05005: referenceLevel
-- statement:
--   Definitions used in the formal proof of the Elliott-Halberstam conjecture: statement and structural results: `referenceLevel`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Level05005.lean

import Mathlib
import Definitions.hex_ef.hex_7b.Def_EH_PrimeFourthMoment

open Finset
open scoped Classical

namespace ElliottHalberstam

/-- A fixed reference cutoff just inside the unconditional range. -/
noncomputable abbrev referenceLevel : ℝ := 49999 / 100000

end ElliottHalberstam


