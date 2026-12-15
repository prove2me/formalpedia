-- Prove2me | Definitions.hex_56.hex_e8.Def_EH_BasicMore
-- name    : EH_BasicMore
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:18:38.336562+00:00
-- url     : https://prove2.me/theorems/56e8778f-0fd8-558c-b890-eaf804037399
-- title:
--   Definitions from Basic: FriedlanderGranvilleStatement
-- statement:
--   Definitions used in the formal proof of the Elliott-Halberstam conjecture: statement and structural results: `FriedlanderGranvilleStatement`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Basic.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_EH_Basic

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- The endpoint statement, in the shape used by formal-conjectures: the bound fails when the sum
runs over all `q ≤ x`. Proved in `ElliottHalberstam/Endpoint.lean`
(`friedlanderGranvilleStatement`); it is elementary. The actual theorem of [FG89] is
`FriedlanderGranvilleStrongStatement` there. -/
def FriedlanderGranvilleStatement : Prop :=
  ¬ ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ Icc 1 x, E x q ≤ C * x / Real.log x ^ A

end ElliottHalberstam


