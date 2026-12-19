-- Prove2me | Definitions.hex_6a.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TwCls
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TwCls
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T01:56:09.139903+00:00
-- url     : https://prove2.me/theorems/6af6059c-d413-5692-91dd-6d1e0d64f47d
-- title:
--   Tw Cls
-- statement:
--   Definitions and structural lemmas for Tw Cls, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/TwCls.lean

import Definitions.hex_f4.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsTw
import Definitions.hex_41.hex_01.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ClsBasic
import Definitions.hex_e9.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_QmapPres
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


