-- Prove2me | Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrable
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitarisableOfSquareIntegrable
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T05:37:23.339652+00:00
-- url     : https://prove2.me/theorems/f3fc725d-b11b-5d90-83d4-ead64c983d45
-- title:
--   Unitarisable Of Square Integrable
-- statement:
--   Definitions and structural lemmas for Unitarisable Of Square Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnitarisableOfSquareIntegrable.lean

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsTemperedCoeff
import Definitions.hex_55.hex_d5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__IsComplementaryProductOfIsCuspidal_082c08aa1e1eebec
import Definitions.hex_fe.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmoothContragredientIrreducibleAndReflexive
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_12.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_GlHomNnrealTrivialOfScalarTrivialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
open MeasureTheory ComplexConjugate
namespace GlobalTheory.SqIntUnit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {N : ℕ}
end GlobalTheory.SqIntUnit


