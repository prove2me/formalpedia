-- Prove2me | Definitions.hex_0a.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumDiagOrderEqOfIntegralTranslateIndicatorRelatiStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumDiagOrderEqOfIntegralTranslateIndicatorRelatiStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T17:07:29.794497+00:00
-- url     : https://prove2.me/theorems/0a5edeea-679f-5969-9652-d823a1dadb9c
-- title:
--   Sum Diag Order Eq Of Integral Translate Indicator Relati Statement
-- statement:
--   Definitions and structural lemmas for Sum Diag Order Eq Of Integral Translate Indicator Relati Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SumDiagOrderEqOfIntegralTranslateIndicatorRelatiStatement.lean

import Mathlib
import Definitions.hex_f2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SumDiagOrderEqOfIntegralTranslateIndicatorRelati
import Mathlib
import Definitions.hex_da.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsPairingSingleNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG GlobalTheory.Hk3 GlobalTheory.FinWeil GlobalTheory.SphTheta ValuativeRel Classical
open GlobalTheory.LFun (HasSatU IsSatVecU heckeVec)
open GlobalTheory.LGrp (bcParam extProd)
open GlobalTheory.WeilM (UG IsQuad Darboux symp sbClass SB IsWeilB IsWeilPair TestClass schr dbl diagCols)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalThetaInertPlace (str chi IsUnramAdd)
open scoped TensorProduct


