-- Prove2me | Definitions.hex_d0.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatIff
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatIff
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:08:30.687129+00:00
-- url     : https://prove2.me/theorems/d05d9980-6024-52ed-b323-1d62ab5aba5f
-- title:
--   SSat Iff
-- statement:
--   Definitions and structural lemmas for SSat Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/SSatIff.lean

import Definitions.hex_0a.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SatIff
import Definitions.hex_16.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TsphVec
import Definitions.hex_85.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatUnit
import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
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


