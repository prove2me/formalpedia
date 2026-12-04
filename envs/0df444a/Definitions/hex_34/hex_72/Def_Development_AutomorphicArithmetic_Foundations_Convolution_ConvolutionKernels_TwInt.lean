-- Prove2me | Definitions.hex_34.hex_72.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TwInt
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TwInt
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T02:49:54.5931+00:00
-- url     : https://prove2.me/theorems/3472b4a7-69d6-5313-a7af-12b39e01d7e4
-- title:
--   Tw Int
-- statement:
--   Definitions and structural lemmas for Tw Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/TwInt.lean

import Definitions.hex_85.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_CuspTrInt
import Definitions.hex_90.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_IntEst
import Definitions.hex_41.hex_6f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KerId
import Definitions.hex_af.hex_42.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_NormLeOfSq
import Definitions.hex_4b.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KvCont
import Definitions.hex_10.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAe
import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QhtBasic
import Definitions.hex_02.hex_98.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QhtTw
import Definitions.hex_e9.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QmapPres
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


