-- Prove2me | Definitions.hex_2f.hex_12.Def_EH_ThetaFormMore
-- name    : EH_ThetaFormMore
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:19:01.575755+00:00
-- url     : https://prove2.me/theorems/2f12f078-a532-5ad0-b9e4-c2b59dc8a879
-- title:
--   Definitions from ThetaForm: ElliottHalberstamConjectureTheta
-- statement:
--   Definitions used in the formal proof of the Elliott-Halberstam conjecture: statement and structural results: `ElliottHalberstamConjectureTheta`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/ThetaForm.lean

import Mathlib
import Definitions.hex_56.hex_e8.Def_EH_BasicMore
import Definitions.hex_c3.hex_af.Def_EH_ThetaForm

open Finset Real ArithmeticFunction

namespace ElliottHalberstam

/-- The Elliott–Halberstam conjecture in the `ϑ` form (open). -/
def ElliottHalberstamConjectureTheta : Prop :=
  ∀ θ : ℝ, θ < 1 → EHLevelTheta θ

end ElliottHalberstam


