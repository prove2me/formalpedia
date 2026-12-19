-- Prove2me | Definitions.hex_33.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_EmbPiInjective
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_EmbPiInjective
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T00:45:13.935406+00:00
-- url     : https://prove2.me/theorems/334ab59a-f68c-542c-bfc5-06a1c1017df7
-- title:
--   Emb Pi Injective
-- statement:
--   Definitions and structural lemmas for Emb Pi Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/ThetaBounds/EmbPiInjective.lean

import Definitions.hex_5a.hex_59.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_ThetaBounds_UnfoldedThetaIntegralConvergesSimilitudeOne
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff
open scoped Classical
namespace UpperTheory.ConvolutionTheory.R2.Ff
open scoped nonZeroDivisors
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
section SlopeTestRemainingChoices
variable {F : Type} [Field F] [NumberField F]
noncomputable def lw (J : (FractionalIdeal (𝓞 F)⁰ F)ˣ) (N : ℕ) (ξ : Fin 4 → F) : ℝ :=
  if ∀ i, ξ i ∈ (J : FractionalIdeal (𝓞 F)⁰ F) then ((1 + ‖embPi F ξ‖) ^ N)⁻¹ else 0
end SlopeTestRemainingChoices
end UpperTheory.ConvolutionTheory.R2.Ff


