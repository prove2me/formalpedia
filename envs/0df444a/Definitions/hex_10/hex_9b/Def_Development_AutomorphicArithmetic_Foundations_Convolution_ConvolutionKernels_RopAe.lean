-- Prove2me | Definitions.hex_10.hex_9b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAe
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAe
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:33:06.992382+00:00
-- url     : https://prove2.me/theorems/109b2db8-54d2-593a-b0c8-87eedbd844f4
-- title:
--   Rop Ae
-- statement:
--   Definitions and structural lemmas for Rop Ae, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/RopAe.lean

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


