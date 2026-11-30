-- Prove2me | Definitions.hex_d6.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SumWcLe
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SumWcLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:47:28.298697+00:00
-- url     : https://prove2.me/theorems/d66245e8-101b-41aa-9ce9-461511b4e3a3
-- title:
--   Sum Wc Le
-- statement:
--   Definitions and structural lemmas for Sum Wc Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/SumWcLe.lean

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
namespace PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
end PI.OrbBoundFW


