-- Prove2me | Definitions.hex_76.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEqStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T19:21:56.493922+00:00
-- url     : https://prove2.me/theorems/7628b14f-fd51-5b06-9846-d6580711cb4b
-- title:
--   Ddc Of Values Eq Statement
-- statement:
--   Definitions and structural lemmas for Ddc Of Values Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEqStatement.lean

import Mathlib
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEq
import Mathlib
import Definitions.hex_3d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPosFrameQuotIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm GlobalTheory.SecForm
open GlobalTheory.GoodMetric (coordVec)
open scoped ContDiff ComplexOrder


