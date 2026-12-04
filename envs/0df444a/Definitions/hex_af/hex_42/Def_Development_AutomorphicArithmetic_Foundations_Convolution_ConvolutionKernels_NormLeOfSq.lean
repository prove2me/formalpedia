-- Prove2me | Definitions.hex_af.hex_42.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_NormLeOfSq
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_NormLeOfSq
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T00:09:31.160512+00:00
-- url     : https://prove2.me/theorems/af42d17e-6076-5026-8ebb-2bbd839d876a
-- title:
--   Norm Le Of Sq
-- statement:
--   Definitions and structural lemmas for Norm Le Of Sq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/NormLeOfSq.lean

import Definitions.hex_ef.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QhtBasic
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


