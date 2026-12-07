-- Prove2me | Definitions.hex_29.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtReprPullbackHolomorphicFderiv
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtReprPullbackHolomorphicFderiv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T19:21:27.641622+00:00
-- url     : https://prove2.me/theorems/29f1ecad-caae-53a4-a32c-b77d479d3792
-- title:
--   Differentiable At Repr Pullback Holomorphic Fderiv
-- statement:
--   Definitions and structural lemmas for Differentiable At Repr Pullback Holomorphic Fderiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferentiableAtReprPullbackHolomorphicFderiv.lean

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_54.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelAtEqSumDOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory Filter Topology
open GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff ComplexConjugate
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
namespace GlobalTheory.CxForm
variable {n : ℕ}
end GlobalTheory.CxForm


