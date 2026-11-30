-- Prove2me | Definitions.hex_49.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_PrvFOfOrbitLetterBounds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_PrvFOfOrbitLetterBounds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T15:02:27.71515+00:00
-- url     : https://prove2.me/theorems/493887f6-60d3-4c5c-af77-b81d1de37d2a
-- title:
--   Prv FOf Orbit Letter Bounds
-- statement:
--   Definitions and structural lemmas for Prv FOf Orbit Letter Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/OrbitValuationBounds/PrvFOfOrbitLetterBounds.lean

import Definitions.hex_9b.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_HidaSetting
import Definitions.hex_32.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_AdmissibleOfJetBounds
import Definitions.hex_7d.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_LossLe
import Definitions.hex_d6.hex_62.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SumWcLe
import Definitions.hex_63.hex_ef.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_SummableTruncatedGeometric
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


