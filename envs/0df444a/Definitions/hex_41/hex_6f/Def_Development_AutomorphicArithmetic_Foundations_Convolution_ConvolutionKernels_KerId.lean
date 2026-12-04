-- Prove2me | Definitions.hex_41.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KerId
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KerId
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:06:37.405553+00:00
-- url     : https://prove2.me/theorems/416f6a77-af79-5f03-b063-ede3b4ab3273
-- title:
--   Ker Id
-- statement:
--   Definitions and structural lemmas for Ker Id, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/KerId.lean

import Definitions.hex_ab.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAdj
import Definitions.hex_10.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAe
import Definitions.hex_08.hex_1c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RconvEqIntegralKernel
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


