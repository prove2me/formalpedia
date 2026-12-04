-- Prove2me | Definitions.hex_05.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisintegrationDensityExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DisintegrationDensityExists
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:11:38.732089+00:00
-- url     : https://prove2.me/theorems/05f941b8-0f97-54bb-9ca4-a84750e8c965
-- title:
--   Disintegration Density Exists
-- statement:
--   Definitions and structural lemmas for Disintegration Density Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DisintegrationDensityExists.lean

import Mathlib
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
import Definitions.hex_93.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MaxWeightGL1EqOne
import Definitions.hex_00.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralTranslateDetOneCompact
import Definitions.hex_c5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalUnipotentVanishing
import Definitions.hex_02.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockUnipotentMapContinuousMulDetOneCompactSuppoStatement
import Definitions.hex_f8.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralUnipotentRadicalCoefficientCoinvariantEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel GlobalTheory.SplitWeil GlobalTheory.StepData
namespace GlobalTheory.CuspCutCoef
end GlobalTheory.CuspCutCoef


