-- Prove2me | Definitions.hex_42.hex_46.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LactSpec
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LactSpec
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:56:38.618343+00:00
-- url     : https://prove2.me/theorems/42465bf3-b078-5eaa-9c64-58faae3c51a8
-- title:
--   Lact Spec
-- statement:
--   Definitions and structural lemmas for Lact Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/LactSpec.lean

import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_aa.hex_df.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LactSpec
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


