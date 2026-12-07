-- Prove2me | Definitions.hex_92.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnChernFormOfGramMatrixAtCoefficientsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnChernFormOfGramMatrixAtCoefficientsStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T19:19:55.802146+00:00
-- url     : https://prove2.me/theorems/925a5922-dc79-5b49-84bb-8a9f7b741f37
-- title:
--   Cont Diff On Chern Form Of Gram Matrix At Coefficients Statement
-- statement:
--   Definitions and structural lemmas for Cont Diff On Chern Form Of Gram Matrix At Coefficients Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnChernFormOfGramMatrixAtCoefficientsStatement.lean

import Mathlib
import Definitions.hex_9d.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnChernFormOfGramMatrixAtCoefficients
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open GlobalTheory.HermFrame GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ContDiff ComplexOrder


