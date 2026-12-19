-- Prove2me | Definitions.hex_29.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_DiagOnly
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_DiagOnly
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:35:53.508208+00:00
-- url     : https://prove2.me/theorems/298aacda-a6a7-5f2c-b7b7-8d59fd418d42
-- title:
--   Diag Only
-- statement:
--   Definitions and structural lemmas for Diag Only, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/DiagOnly.lean

import Mathlib
import Definitions.hex_9c.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TrDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic UpperTheory.ConvolutionTheory.C
open scoped InnerProductSpace
namespace UpperTheory.ConvolutionTheory.L1
section SlopeTestRemainingChoices
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
def P2M_DiagOnly_cmp (Z : Submodule ℂ H) [FiniteDimensional ℂ Z] (T : H →L[ℂ] H) : Z →ₗ[ℂ] Z :=
  (Z.orthogonalProjectionOnto : H →L[ℂ] Z).toLinearMap ∘ₗ T.toLinearMap ∘ₗ Z.subtype
end SlopeTestRemainingChoices
section Aux2
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end Aux2
end UpperTheory.ConvolutionTheory.L1


