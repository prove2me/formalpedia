-- Prove2me | Definitions.hex_f5.hex_67.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ConjCarries
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ConjCarries
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T02:06:40.438824+00:00
-- url     : https://prove2.me/theorems/f567baf2-64ab-5101-96af-12ac531732a8
-- title:
--   Conj Carries
-- statement:
--   Definitions and structural lemmas for Conj Carries, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/ConjCarries.lean

import Definitions.hex_f4.hex_fe.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsTw
import Definitions.hex_84.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExSummand
import Definitions.hex_6a.hex_f6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TwCls
import Definitions.hex_1e.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_TwUnitary
import Definitions.hex_00.hex_29.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_GalCentral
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


