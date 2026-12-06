-- Prove2me | Definitions.hex_39.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_AnnVac
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_AnnVac
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:20:34.028691+00:00
-- url     : https://prove2.me/theorems/397737e1-7b18-56fd-8879-dfe926e50841
-- title:
--   Ann Vac
-- statement:
--   Definitions and structural lemmas for Ann Vac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/AnnVac.lean

import Definitions.hex_fc.hex_74.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_XApply
import Definitions.hex_62.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_AtLaws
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.R2.Fo
open scoped Classical
section SlopeTestRemainingChoices
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
noncomputable def kA (δ : F) : Fin 4 → A F := ![1, 1, 2, -2 * rt δ]
noncomputable def qG (δ : F) (v : V4 F) : A F := v 0 ^ 2 + v 1 ^ 2 + 2 * (v 2 ^ 2 - rt δ * v 3 ^ 2)
end SlopeTestRemainingChoices


