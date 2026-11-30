-- Prove2me | Definitions.hex_32.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_AdmissibleOfJetBounds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_AdmissibleOfJetBounds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:50:01.439055+00:00
-- url     : https://prove2.me/theorems/329f5e87-540c-41b4-a178-25ab63f2c7c2
-- title:
--   Admissible Of Jet Bounds
-- statement:
--   Definitions and structural lemmas for Admissible Of Jet Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/AdmissibleOfJetBounds.lean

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


