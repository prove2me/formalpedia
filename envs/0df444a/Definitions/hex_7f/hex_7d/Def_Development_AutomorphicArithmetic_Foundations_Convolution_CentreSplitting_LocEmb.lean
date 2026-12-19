-- Prove2me | Definitions.hex_7f.hex_7d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocEmb
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocEmb
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:01:26.16579+00:00
-- url     : https://prove2.me/theorems/7f7d14e8-e43f-5c6f-85e4-27563d7c27bb
-- title:
--   Loc Emb
-- statement:
--   Definitions and structural lemmas for Loc Emb, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/LocEmb.lean

import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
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


