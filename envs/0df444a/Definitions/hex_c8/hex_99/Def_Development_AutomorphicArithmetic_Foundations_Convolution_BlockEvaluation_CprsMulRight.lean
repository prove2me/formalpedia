-- Prove2me | Definitions.hex_c8.hex_99.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_CprsMulRight
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_CprsMulRight
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:43:19.558997+00:00
-- url     : https://prove2.me/theorems/c89946fe-4656-5708-872d-09501ebf9185
-- title:
--   Cprs Mul Right
-- statement:
--   Definitions and structural lemmas for Cprs Mul Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockEvaluation/CprsMulRight.lean

import Definitions.hex_99.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockEvaluation_TruncSpec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter Topology UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Ci
section SlopeTestRemainingChoices
open scoped InnerProductSpace
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
noncomputable def cprs (E : Submodule ℂ H) [FiniteDimensional ℂ E] (T : H →L[ℂ] H) : Module.End ℂ E :=
  (E.orthogonalProjection : H →ₗ[ℂ] E) ∘ₗ (T : H →ₗ[ℂ] H) ∘ₗ E.subtype
end SlopeTestRemainingChoices


