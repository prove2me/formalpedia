-- Prove2me | Definitions.hex_0d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSumLeibniz
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSumLeibniz
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T19:16:29.533002+00:00
-- url     : https://prove2.me/theorems/0db3ffdb-1944-5d72-b7c5-91253617a653
-- title:
--   Dbar Sum Leibniz
-- statement:
--   Definitions and structural lemmas for Dbar Sum Leibniz, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarSumLeibniz.lean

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
namespace GlobalTheory.CxForm
end GlobalTheory.CxForm


