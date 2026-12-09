-- Prove2me | Definitions.hex_06.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialChartSmoothForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentialChartSmoothForm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T17:53:26.658353+00:00
-- url     : https://prove2.me/theorems/060638e3-f327-5ec5-a31f-e4b4f449843d
-- title:
--   Exponential Chart Smooth Form
-- statement:
--   Definitions and structural lemmas for Exponential Chart Smooth Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentialChartSmoothForm.lean

import Mathlib
import Definitions.hex_a6.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousAndSmul
import Definitions.hex_47.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffCutoffStatement
import Definitions.hex_e0.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterIntegralSmoothStatement
import Definitions.hex_cc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveQuadraticUniformLowerBoundStatement
import Definitions.hex_2e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalInverseFstProdStatement
import Definitions.hex_3f.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFderivDetStatement
import Definitions.hex_c2.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChangeOfVariablesInjectiveIndicatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory GlobalTheory.ChernReg
open scoped ContDiff
namespace GlobalTheory
end GlobalTheory


