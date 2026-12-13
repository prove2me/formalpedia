-- Prove2me | Definitions.hex_2e.hex_2f.Def_EH_SiegelApplication
-- name    : EH_SiegelApplication
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:22:53.459484+00:00
-- url     : https://prove2.me/theorems/2e2f7121-a19e-5312-a8ea-e8bb023ed422
-- title:
--   The entire function (s − 1)ζ(s)
-- statement:
--   Defines the entire function $s \mapsto (s - 1)\zeta(s)$, with value $1$ at $s = 1$ (`zetaEntire`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelApplication.lean

import Mathlib
import Definitions.hex_64.hex_4b.Def_EH_LFunctionStrip
import Definitions.hex_77.hex_7e.Def_EH_SiegelCoefficients

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter

namespace ElliottHalberstam

/-- The entire function `(s − 1) ζ(s)`. -/
noncomputable def zetaEntire : ℂ → ℂ := LFunctionTrivChar₁ 1

end ElliottHalberstam


