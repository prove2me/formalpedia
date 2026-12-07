-- Prove2me | Definitions.hex_76.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCompHolomorphicStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCompHolomorphicStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T19:19:48.61011+00:00
-- url     : https://prove2.me/theorems/76f30eda-ede6-5221-8453-759c719e4d7d
-- title:
--   Dbar Comp Holomorphic Statement
-- statement:
--   Definitions and structural lemmas for Dbar Comp Holomorphic Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarCompHolomorphicStatement.lean

import Mathlib
import Definitions.hex_1a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarCompHolomorphic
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
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm
open scoped ComplexConjugate ContDiff


