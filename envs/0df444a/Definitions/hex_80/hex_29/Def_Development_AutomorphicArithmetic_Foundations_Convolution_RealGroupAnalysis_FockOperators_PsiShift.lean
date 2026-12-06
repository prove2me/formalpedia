-- Prove2me | Definitions.hex_80.hex_29.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_PsiShift
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_FockOperators_PsiShift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:59:43.209245+00:00
-- url     : https://prove2.me/theorems/802943e7-a8e7-542c-86a9-f90109a87e82
-- title:
--   Psi Shift
-- statement:
--   Definitions and structural lemmas for Psi Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/RealGroupAnalysis/FockOperators/PsiShift.lean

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
section
variable {F : Type} [Field F] [NumberField F]
variable [IsTotallyReal F]
end


