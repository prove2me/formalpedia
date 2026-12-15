-- Prove2me | Definitions.hex_ef.hex_7b.Def_EH_PrimeFourthMoment
-- name    : EH_PrimeFourthMoment
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:19:57.28665+00:00
-- url     : https://prove2.me/theorems/ef7b3547-4ac6-5461-903d-db2c183136f9
-- title:
--   Definitions from PrimeFourthMoment: exceptionalFourth
-- statement:
--   Definitions used in the formal proof of the Elliott-Halberstam conjecture: statement and structural results: `exceptionalFourth`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/PrimeFourthMoment.lean

import Mathlib
import Definitions.hex_f3.hex_69.Def_EH_ExceptionalModuli

open Finset
open scoped Classical

namespace ElliottHalberstam

/-- Fourth powers of the worst residue errors on the exceptional moduli.
No hypothesis about the location of a maximising residue is imposed. -/
noncomputable def exceptionalFourth (σ θ A : ℝ) (x : ℕ) : ℝ :=
  ∑ q ∈ exceptionalModuli σ θ A x, E x q ^ 4

end ElliottHalberstam


