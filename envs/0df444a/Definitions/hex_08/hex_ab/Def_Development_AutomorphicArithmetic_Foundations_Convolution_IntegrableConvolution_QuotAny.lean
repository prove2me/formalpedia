-- Prove2me | Definitions.hex_08.hex_ab.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_QuotAny
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_QuotAny
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:41:56.399827+00:00
-- url     : https://prove2.me/theorems/08ab737c-bbda-5531-95cc-372c752291bd
-- title:
--   Quot Any
-- statement:
--   Definitions and structural lemmas for Quot Any, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/QuotAny.lean

import Mathlib
import Definitions.hex_e3.hex_89.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ClosedProperAlt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal
namespace UpperTheory.ConvolutionTheory.L1
section QuotAnyAux
variable {X T : Type} [Group X] [MeasurableSpace X] [MeasurableMul₂ X] [Group T] [MeasurableSpace T]
  [MeasurableInv T]
end QuotAnyAux
section QuotAnyReal
variable {X : Type} [MeasurableSpace X]
end QuotAnyReal
section QuotAnyMain
variable {X T : Type} [Group X] [MeasurableSpace X] [MeasurableMul₂ X] [Group T] [MeasurableSpace T]
  [MeasurableInv T]
end QuotAnyMain
end UpperTheory.ConvolutionTheory.L1


