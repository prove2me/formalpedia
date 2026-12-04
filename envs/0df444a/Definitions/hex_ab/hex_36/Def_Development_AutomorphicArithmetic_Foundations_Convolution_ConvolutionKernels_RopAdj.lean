-- Prove2me | Definitions.hex_ab.hex_36.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAdj
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_RopAdj
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:38:02.35706+00:00
-- url     : https://prove2.me/theorems/ab363b42-6952-51e8-9103-2abb86281cf9
-- title:
--   Rop Adj
-- statement:
--   Definitions and structural lemmas for Rop Adj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/RopAdj.lean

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


