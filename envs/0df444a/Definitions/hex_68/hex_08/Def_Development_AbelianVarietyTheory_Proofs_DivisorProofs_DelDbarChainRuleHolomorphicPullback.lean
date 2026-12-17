-- Prove2me | Definitions.hex_68.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarChainRuleHolomorphicPullback
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelDbarChainRuleHolomorphicPullback
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:07:40.310252+00:00
-- url     : https://prove2.me/theorems/68085a0e-2565-5f8d-8dae-8ba4932f2b91
-- title:
--   Del Dbar Chain Rule Holomorphic Pullback
-- statement:
--   Definitions and structural lemmas for Del Dbar Chain Rule Holomorphic Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DelDbarChainRuleHolomorphicPullback.lean

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_3f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnCoefficientsComplexFormMulStatement
import Definitions.hex_04.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocalStatement
import Definitions.hex_f2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLeibnizOfCommuteStatement
import Definitions.hex_14.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorDbarOperatorPullbackConstantFormHolomStatement
import Definitions.hex_b6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WirtingerDerivsCompHolomorphicPullbackDzStatement
import Definitions.hex_52.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnReprPullbackComplexFormFderivStatement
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
namespace GlobalTheory.CxForm.PullChain
variable {n : ℕ}
end GlobalTheory.CxForm.PullChain


