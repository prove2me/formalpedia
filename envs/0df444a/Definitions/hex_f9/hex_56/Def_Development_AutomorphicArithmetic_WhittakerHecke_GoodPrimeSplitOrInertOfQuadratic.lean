-- Prove2me | Definitions.hex_f9.hex_56.Def_Development_AutomorphicArithmetic_WhittakerHecke_GoodPrimeSplitOrInertOfQuadratic
-- name    : Development_AutomorphicArithmetic_WhittakerHecke_GoodPrimeSplitOrInertOfQuadratic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T00:53:38.778531+00:00
-- url     : https://prove2.me/theorems/f956a426-de67-574f-848f-82202db63ae2
-- title:
--   Good Prime Split Or Inert Of Quadratic
-- statement:
--   Definitions and structural lemmas for Good Prime Split Or Inert Of Quadratic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/GoodPrimeSplitOrInertOfQuadratic.lean

import Definitions.hex_d6.hex_d3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_Entire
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
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical ComplexOrder
section
variable {E : Type} [Field E] [NumberField E]
end


