-- Prove2me | Definitions.hex_50.hex_dd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistExAlt
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistExAlt
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:56:25.561944+00:00
-- url     : https://prove2.me/theorems/50dd5666-5b4c-5b30-bb0a-24b6478f176c
-- title:
--   Gal Twist Ex Alt
-- statement:
--   Definitions and structural lemmas for Gal Twist Ex Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/GalTwistExAlt.lean

import Definitions.hex_b6.hex_cf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalEquiv
import Definitions.hex_1c.hex_1f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalCusp
import Definitions.hex_ef.hex_ff.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TwOpEx
import Definitions.hex_1d.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_PresOfOrder
import Definitions.hex_02.hex_19.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdHeight
import Definitions.hex_5c.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_CommProj
import Definitions.hex_ff.hex_0b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalTwistEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.CuspidalProjection PositivityTheory.Rg.Tf.Core UpperTheory.ConvolutionTheory.K
open scoped InnerProductSpace


