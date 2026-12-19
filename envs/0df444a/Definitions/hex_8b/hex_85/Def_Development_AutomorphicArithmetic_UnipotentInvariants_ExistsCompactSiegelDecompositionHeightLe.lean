-- Prove2me | Definitions.hex_8b.hex_85.Def_Development_AutomorphicArithmetic_UnipotentInvariants_ExistsCompactSiegelDecompositionHeightLe
-- name    : Development_AutomorphicArithmetic_UnipotentInvariants_ExistsCompactSiegelDecompositionHeightLe
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:58:56.002732+00:00
-- url     : https://prove2.me/theorems/8b85deed-eec5-5266-9f7f-83de5f11d88d
-- title:
--   Exists Compact Siegel Decomposition Height Le
-- statement:
--   Definitions and structural lemmas for Exists Compact Siegel Decomposition Height Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/UnipotentInvariants/ExistsCompactSiegelDecompositionHeightLe.lean

import Definitions.hex_7f.hex_ca.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_ThetaLiftEqAnisotropicPart
import Definitions.hex_9a.hex_84.Def_GroundTheory_AutomorphicForms_ReductionIdele
import Definitions.hex_b8.hex_e6.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalLattice
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Ff UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
section SlopeTestRemainingChoices
variable {E : Type} [Field E] [NumberField E]
variable [IsTotallyComplex E]
end SlopeTestRemainingChoices


