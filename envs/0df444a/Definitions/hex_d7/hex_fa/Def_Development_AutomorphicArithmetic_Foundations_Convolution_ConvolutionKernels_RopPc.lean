-- Prove2me | Definitions.hex_d7.hex_fa.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopPc
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopPc
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:58:36.708607+00:00
-- url     : https://prove2.me/theorems/d7fa1f50-d1c1-56b7-a4b9-dc260065ecce
-- title:
--   Rop Pc
-- statement:
--   Definitions and structural lemmas for Rop Pc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/RopPc.lean

import Definitions.hex_5c.hex_85.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_CommProj
import Definitions.hex_ab.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAdj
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


