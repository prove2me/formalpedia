-- Prove2me | Definitions.hex_f8.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityPullbackEqNormSqDetMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopDegreeDensityPullbackEqNormSqDetMul
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-07T19:16:21.391893+00:00
-- url     : https://prove2.me/theorems/f841db06-17ba-533b-8dd5-ec55a12e6ec8
-- title:
--   Top Degree Density Pullback Eq Norm Sq Det Mul
-- statement:
--   Definitions and structural lemmas for Top Degree Density Pullback Eq Norm Sq Det Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopDegreeDensityPullbackEqNormSqDetMul.lean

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
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open scoped ComplexConjugate
namespace GlobalTheory.CxForm
open Module
variable {K M : Type} [Field K] [AddCommGroup M] [Module K M]
end GlobalTheory.CxForm


