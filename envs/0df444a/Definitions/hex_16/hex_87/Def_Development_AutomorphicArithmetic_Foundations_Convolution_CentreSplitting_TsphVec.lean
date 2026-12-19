-- Prove2me | Definitions.hex_16.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TsphVec
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TsphVec
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T01:59:14.778344+00:00
-- url     : https://prove2.me/theorems/1687ef6c-6402-58ce-b489-40a9affec3a7
-- title:
--   Tsph Vec
-- statement:
--   Definitions and structural lemmas for Tsph Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/TsphVec.lean

import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_1f.hex_95.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_RhoLoc
import Definitions.hex_55.hex_0f.Def_GroundTheory_IdeleRoots_TorusPowers_SatakeBoundAdic
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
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
section SlopeTestRemainingChoices
open UpperTheory.ConvolutionTheory GlobalTheory.LFun Formalism.UG
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL K n)) [μ.IsHaarMeasure] (w : Pl K)
end SlopeTestRemainingChoices


