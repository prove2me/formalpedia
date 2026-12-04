-- Prove2me | Definitions.hex_37.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivGroupFormalChartOfConnected
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivGroupFormalChartOfConnected
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T01:31:15.724739+00:00
-- url     : https://prove2.me/theorems/3770a346-aee2-5a8d-a4b1-fafb25203213
-- title:
--   Exists PDiv Group Formal Chart Of Connected
-- statement:
--   Definitions and structural lemmas for Exists PDiv Group Formal Chart Of Connected, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPDivGroupFormalChartOfConnected.lean

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_70.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNaturaStatement
import Definitions.hex_b6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatesOfIsConnectedStatement
import Definitions.hex_c1.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdicCompleteSpanNatCastStatement
import Definitions.hex_d3.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerTensorStatement
import Definitions.hex_25.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeriesOfCompatibleStatement
import Definitions.hex_c9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveEvalTmulStatement
import Definitions.hex_39.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffEqZeroOfEvalEqComulStatement
import Definitions.hex_a1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalChartGroupLawEvalRightUnitStatement
import Definitions.hex_98.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalSwapEqStatement
import Definitions.hex_ec.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AssocEvalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct
namespace GlobalTheory.ChartEx
end GlobalTheory.ChartEx


