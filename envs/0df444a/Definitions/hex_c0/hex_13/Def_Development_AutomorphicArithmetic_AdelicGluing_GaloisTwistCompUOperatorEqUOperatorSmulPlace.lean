-- Prove2me | Definitions.hex_c0.hex_13.Def_Development_AutomorphicArithmetic_AdelicGluing_GaloisTwistCompUOperatorEqUOperatorSmulPlace
-- name    : Development_AutomorphicArithmetic_AdelicGluing_GaloisTwistCompUOperatorEqUOperatorSmulPlace
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:51:20.521039+00:00
-- url     : https://prove2.me/theorems/c01331db-b03f-5c23-a665-eac0317b47f7
-- title:
--   Galois Twist Comp UOperator Eq UOperator Smul Place
-- statement:
--   Definitions and structural lemmas for Galois Twist Comp UOperator Eq UOperator Smul Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/GaloisTwistCompUOperatorEqUOperatorSmulPlace.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_b5.hex_48.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TwistUnitary
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_8b.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_UiwPow
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_17.hex_72.Def_Development_AutomorphicArithmetic_AdelicGluing_ExistsGaloisTransportLocalGLPreservingIwahori
import Definitions.hex_4a.hex_98.Def_Development_AutomorphicArithmetic_AdelicGluing_GalTwistFinProjEqOfGalAdFinEmbEq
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


