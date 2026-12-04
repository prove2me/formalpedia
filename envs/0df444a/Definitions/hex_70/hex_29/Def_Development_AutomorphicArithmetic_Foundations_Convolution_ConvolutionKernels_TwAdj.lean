-- Prove2me | Definitions.hex_70.hex_29.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TwAdj
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_TwAdj
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T23:39:38.010049+00:00
-- url     : https://prove2.me/theorems/7029f6f1-3cf5-58d3-87d8-324c0d2e0b2b
-- title:
--   Tw Adj
-- statement:
--   Definitions and structural lemmas for Tw Adj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/TwAdj.lean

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


