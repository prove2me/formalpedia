-- Prove2me | Definitions.hex_85.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_CuspTrInt
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_CuspTrInt
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:12:13.072607+00:00
-- url     : https://prove2.me/theorems/8595fba0-a3c0-58d1-84ac-9b17d7ca3efe
-- title:
--   Cusp Tr Int
-- statement:
--   Definitions and structural lemmas for Cusp Tr Int, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/CuspTrInt.lean

import Definitions.hex_12.hex_3a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_HsOfKer
import Definitions.hex_5c.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TraceKer
import Definitions.hex_ab.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAdj
import Definitions.hex_d7.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopPc
import Definitions.hex_10.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAe
import Definitions.hex_4b.hex_f4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KvCont
import Definitions.hex_70.hex_29.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TwAdj
import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QhtBasic
import Definitions.hex_af.hex_42.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_NormLeOfSq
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


