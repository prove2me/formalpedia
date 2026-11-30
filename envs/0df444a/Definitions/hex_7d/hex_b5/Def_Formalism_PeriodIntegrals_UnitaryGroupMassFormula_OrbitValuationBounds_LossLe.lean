-- Prove2me | Definitions.hex_7d.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_LossLe
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_LossLe
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:41:34.048534+00:00
-- url     : https://prove2.me/theorems/7db5f19f-90c8-53fd-a8ef-d4c9fc38220b
-- title:
--   Loss Le
-- statement:
--   Definitions and structural lemmas for Loss Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/LossLe.lean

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


