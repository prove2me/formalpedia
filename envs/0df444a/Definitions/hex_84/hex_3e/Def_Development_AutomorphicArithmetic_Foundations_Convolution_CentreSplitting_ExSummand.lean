-- Prove2me | Definitions.hex_84.hex_3e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExSummand
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExSummand
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T02:02:44.055169+00:00
-- url     : https://prove2.me/theorems/843e32f0-fe68-5500-842c-2542c50f74a2
-- title:
--   Ex Summand
-- statement:
--   Definitions and structural lemmas for Ex Summand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/ExSummand.lean

import Definitions.hex_0b.hex_26.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FormsIrr
import Definitions.hex_41.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FormsClosure
import Definitions.hex_98.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ClosureSummand
import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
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


