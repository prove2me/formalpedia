-- Prove2me | Definitions.hex_11.hex_e4.Def_Development_AutomorphicArithmetic_AdelicGluing_CuspidalProjectionCcStarTensIsLeftSmooth
-- name    : Development_AutomorphicArithmetic_AdelicGluing_CuspidalProjectionCcStarTensIsLeftSmooth
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:47:51.173383+00:00
-- url     : https://prove2.me/theorems/11e42d53-eaa1-5a63-b294-d0f654d34ff5
-- title:
--   Cuspidal Projection Cc Star Tens Is Left Smooth
-- statement:
--   Definitions and structural lemmas for Cuspidal Projection Cc Star Tens Is Left Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/CuspidalProjectionCcStarTensIsLeftSmooth.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_dc.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LeftSm
import Definitions.hex_20.hex_9e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_InvSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
open scoped ComplexConjugate


