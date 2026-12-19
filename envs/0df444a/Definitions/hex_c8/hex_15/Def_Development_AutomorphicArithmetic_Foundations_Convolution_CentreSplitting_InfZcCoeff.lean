-- Prove2me | Definitions.hex_c8.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_InfZcCoeff
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_InfZcCoeff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T02:07:12.084052+00:00
-- url     : https://prove2.me/theorems/c815bc31-5b40-5ad4-936b-92fdef109b5d
-- title:
--   Inf Zc Coeff
-- statement:
--   Definitions and structural lemmas for Inf Zc Coeff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/InfZcCoeff.lean

import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_12.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CapZcMemOfE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V


