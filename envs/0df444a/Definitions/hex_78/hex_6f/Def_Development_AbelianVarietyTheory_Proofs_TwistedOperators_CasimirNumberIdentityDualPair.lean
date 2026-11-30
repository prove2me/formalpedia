-- Prove2me | Definitions.hex_78.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPair
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPair
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T07:50:33.394005+00:00
-- url     : https://prove2.me/theorems/786f3b0e-8170-40b6-82cd-6210884a04a4
-- title:
--   Casimir Number Identity Dual Pair
-- statement:
--   Definitions and structural lemmas for Casimir Number Identity Dual Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CasimirNumberIdentityDualPair.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
namespace GlobalTheory.CasimirNumber
def sqSum (l : List ℚ) : ℚ := (l.map fun x => x ^ 2).sum
end GlobalTheory.CasimirNumber


