-- Prove2me | Definitions.hex_c3.hex_d3.Def_Development_AutomorphicArithmetic_AdelicGluing_HeckeOperatorAdjointInvEqHeckeOperator
-- name    : Development_AutomorphicArithmetic_AdelicGluing_HeckeOperatorAdjointInvEqHeckeOperator
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:03:08.785061+00:00
-- url     : https://prove2.me/theorems/c3d36b67-3163-55dc-acde-4e03eb0d79ce
-- title:
--   Hecke Operator Adjoint Inv Eq Hecke Operator
-- statement:
--   Definitions and structural lemmas for Hecke Operator Adjoint Inv Eq Hecke Operator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/HeckeOperatorAdjointInvEqHeckeOperator.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_8f.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_HopOloc
import Definitions.hex_5b.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_OlocEx
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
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


