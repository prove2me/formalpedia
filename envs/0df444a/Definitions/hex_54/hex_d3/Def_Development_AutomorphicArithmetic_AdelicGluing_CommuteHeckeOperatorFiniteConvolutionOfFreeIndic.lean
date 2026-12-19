-- Prove2me | Definitions.hex_54.hex_d3.Def_Development_AutomorphicArithmetic_AdelicGluing_CommuteHeckeOperatorFiniteConvolutionOfFreeIndic
-- name    : Development_AutomorphicArithmetic_AdelicGluing_CommuteHeckeOperatorFiniteConvolutionOfFreeIndic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T02:05:10.548712+00:00
-- url     : https://prove2.me/theorems/54d33246-5436-5659-aca6-aa9bc32fc192
-- title:
--   Commute Hecke Operator Finite Convolution Of Free Indic
-- statement:
--   Definitions and structural lemmas for Commute Hecke Operator Finite Convolution Of Free Indic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/CommuteHeckeOperatorFiniteConvolutionOfFreeIndic.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_31.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_NormIntLe
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_fc.hex_1b.Def_Development_AutomorphicArithmetic_AdelicGluing_OfinDoubleCosetIndicatorEqHop
import Definitions.hex_c3.hex_d3.Def_Development_AutomorphicArithmetic_AdelicGluing_HeckeOperatorAdjointInvEqHeckeOperator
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


