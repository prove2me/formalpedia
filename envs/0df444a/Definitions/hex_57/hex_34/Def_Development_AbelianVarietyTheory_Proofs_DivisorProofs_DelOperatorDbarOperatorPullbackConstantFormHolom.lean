-- Prove2me | Definitions.hex_57.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorDbarOperatorPullbackConstantFormHolom
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorDbarOperatorPullbackConstantFormHolom
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:10:34.465414+00:00
-- url     : https://prove2.me/theorems/5734e593-7f4a-5186-8634-e3cd6e31d6e9
-- title:
--   Del Operator Dbar Operator Pullback Constant Form Holom
-- statement:
--   Definitions and structural lemmas for Del Operator Dbar Operator Pullback Constant Form Holom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelOperatorDbarOperatorPullbackConstantFormHolom.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_54.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPullbackHolomorphicZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CxForm GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff ComplexConjugate Topology
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CxForm.PullDelClosed
open GlobalTheory.CxForm.FormMul GlobalTheory.CxForm.PullClosed
variable {n m : ℕ}
end GlobalTheory.CxForm.PullDelClosed


