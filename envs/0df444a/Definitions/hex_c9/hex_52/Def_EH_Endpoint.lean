-- Prove2me | Definitions.hex_c9.hex_52.Def_EH_Endpoint
-- name    : EH_Endpoint
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:19:01.973195+00:00
-- url     : https://prove2.me/theorems/c952fb74-6ae5-533f-9cec-9f55fb6fa33d
-- title:
--   Definitions from Endpoint: FriedlanderGranvilleStrongStatement
-- statement:
--   Definitions used in the formal proof of the Elliott-Halberstam conjecture: statement and structural results: `FriedlanderGranvilleStrongStatement`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/Endpoint.lean

import Mathlib
import Definitions.hex_56.hex_e8.Def_EH_BasicMore
import Definitions.hex_cf.hex_7f.Def_EH_Basic

open Finset Real

namespace ElliottHalberstam

/-- **Friedlander–Granville** [FG89], as a statement (not proved here): for every `B > 0` the
Elliott–Halberstam bound already fails with the sum over `q ≤ x / (log x)^B`. This, rather than
`FriedlanderGranvilleStatement`, is the real content of their theorem. -/
def FriedlanderGranvilleStrongStatement : Prop :=
  ∀ B : ℝ, 0 < B → ¬ ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℕ, 2 < x →
    ∑ q ∈ Icc 1 ⌊(x : ℝ) / Real.log x ^ B⌋₊, E x q ≤ C * x / Real.log x ^ A

end ElliottHalberstam


