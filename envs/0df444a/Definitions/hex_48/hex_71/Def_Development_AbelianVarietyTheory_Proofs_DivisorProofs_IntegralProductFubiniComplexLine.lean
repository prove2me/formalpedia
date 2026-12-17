-- Prove2me | Definitions.hex_48.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralProductFubiniComplexLine
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralProductFubiniComplexLine
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:45:04.690923+00:00
-- url     : https://prove2.me/theorems/48716a1d-21d4-5ddf-8f26-132f77ba94b9
-- title:
--   Integral Product Fubini Complex Line
-- statement:
--   Definitions and structural lemmas for Integral Product Fubini Complex Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralProductFubiniComplexLine.lean

import Mathlib
import Definitions.hex_50.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppendVMemFamAtlasTarget
import Definitions.hex_3d.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeadLastMeasMeasurePreserving
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set MeasureTheory
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.CxForm GlobalTheory.BcUnique
open scoped ContDiff Real Topology
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BcUnique
end GlobalTheory.BcUnique


