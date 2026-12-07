-- Prove2me | Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEq
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcOfValuesEq
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T19:20:02.419219+00:00
-- url     : https://prove2.me/theorems/05d3733e-36e1-53f5-b836-bc4ccb1e28e9
-- title:
--   Ddc Of Values Eq
-- statement:
--   Definitions and structural lemmas for Ddc Of Values Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcOfValuesEq.lean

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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.SecForm.DdcValues
variable {n : ℕ}
end GlobalTheory.SecForm.DdcValues
namespace GlobalTheory.SecForm
open DdcValues
end GlobalTheory.SecForm


