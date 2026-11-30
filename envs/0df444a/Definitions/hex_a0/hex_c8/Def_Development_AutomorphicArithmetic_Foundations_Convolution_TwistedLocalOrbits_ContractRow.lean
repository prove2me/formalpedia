-- Prove2me | Definitions.hex_a0.hex_c8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractRow
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractRow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:12:21.36993+00:00
-- url     : https://prove2.me/theorems/a0c882fa-10eb-59be-a251-d8f393c0ca0e
-- title:
--   Contract Row
-- statement:
--   Definitions and structural lemmas for Contract Row, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ContractRow.lean

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix UpperTheory.ConvolutionTheory.Loc
namespace UpperTheory.ConvolutionTheory.Loc
variable {E : Type} [Field E] [ValuativeRel E]
def Nr (γ : ValueGroupWithZero E) (a a' : E) : Prop :=
  valuation E a ≤ 1 ∧ valuation E a' ≤ 1 ∧ valuation E (a - a') ≤ γ
variable [TopologicalSpace E] [IsNonarchimedeanLocalField E]
end UpperTheory.ConvolutionTheory.Loc


