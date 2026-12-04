-- Prove2me | Definitions.hex_1c.hex_1f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalCusp
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_GalCusp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:57:04.605252+00:00
-- url     : https://prove2.me/theorems/1c1fd940-6c5b-5679-a292-44f4ced0beab
-- title:
--   Gal Cusp
-- statement:
--   Definitions and structural lemmas for Gal Cusp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/GalCusp.lean

import Definitions.hex_e9.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QmapPres
import Definitions.hex_3f.hex_a2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AdBasic
import Definitions.hex_1d.hex_78.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_PresOfOrder
import Definitions.hex_59.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_AutOrder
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


