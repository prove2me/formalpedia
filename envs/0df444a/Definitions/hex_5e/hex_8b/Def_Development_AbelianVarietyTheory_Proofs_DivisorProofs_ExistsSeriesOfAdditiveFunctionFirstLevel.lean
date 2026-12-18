-- Prove2me | Definitions.hex_5e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeriesOfAdditiveFunctionFirstLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeriesOfAdditiveFunctionFirstLevel
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T02:42:36.427179+00:00
-- url     : https://prove2.me/theorems/5e8b7ed1-5ee2-55c3-9b11-938cb78ac6e6
-- title:
--   Exists Series Of Additive Function First Level
-- statement:
--   Definitions and structural lemmas for Exists Series Of Additive Function First Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSeriesOfAdditiveFunctionFirstLevel.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_88.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSquareCoordinatesPresentLevels
import Definitions.hex_dd.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionsEqSeriesInChart
import Definitions.hex_96.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricFormalGroupCocycleIffMemCocycles
import Definitions.hex_dd.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CounitCotangentClassPowerSeriesEvalAtNilpotent
import Definitions.hex_7d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupFormalLawCoordinates
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectedPDivGroupHomCoordinatesExistsUnique
import Definitions.hex_54.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesEvalTwoGroupsRules
import Definitions.hex_42.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMapOfNatMultipleFormalGroupLawStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Katz.Chart
end GlobalTheory.Katz.Chart


