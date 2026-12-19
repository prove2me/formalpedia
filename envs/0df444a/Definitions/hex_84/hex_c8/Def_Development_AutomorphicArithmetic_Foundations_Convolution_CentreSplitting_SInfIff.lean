-- Prove2me | Definitions.hex_84.hex_c8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SInfIff
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SInfIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T02:10:50.293829+00:00
-- url     : https://prove2.me/theorems/84c8d7d5-e8c7-51bb-9c08-a5aeb654201a
-- title:
--   SInf Iff
-- statement:
--   Definitions and structural lemmas for SInf Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/SInfIff.lean

import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_c8.hex_15.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_InfZcCoeff
import Definitions.hex_12.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CapZcMemOfE
import Definitions.hex_97.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LactCenGen
import Definitions.hex_a6.hex_70.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_ExpGen
import Definitions.hex_f0.hex_81.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DiracSep
import Definitions.hex_41.hex_01.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ClsBasic
import Definitions.hex_0b.hex_26.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FormsIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum
open GlobalTheory.CuspRep (CuspSub GA Af Ad finGL locGL)
open UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Dp UpperTheory.V
open scoped TensorProduct


