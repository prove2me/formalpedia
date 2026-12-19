-- Prove2me | Definitions.hex_8a.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_UiwFin
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_UiwFin
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T00:53:49.093333+00:00
-- url     : https://prove2.me/theorems/8a870cd7-849d-5f93-9ac0-3832424e0ef8
-- title:
--   Uiw Fin
-- statement:
--   Definitions and structural lemmas for Uiw Fin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/GeneralizedMeasures/UiwFin.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_03.hex_fd.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_StepFin
import Definitions.hex_55.hex_10.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_UiwMul
import Definitions.hex_e7.hex_8f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_HopBasic
import Definitions.hex_8b.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_UiwPow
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


