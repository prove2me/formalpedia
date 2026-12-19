-- Prove2me | Definitions.hex_98.hex_00.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ClosureSummand
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ClosureSummand
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:00:12.00996+00:00
-- url     : https://prove2.me/theorems/98000b96-e872-5796-b15a-af06ff59fdf3
-- title:
--   Closure Summand
-- statement:
--   Definitions and structural lemmas for Closure Summand, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/ClosureSummand.lean

import Definitions.hex_ad.hex_9f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LocalRepresentationL2
import Definitions.hex_41.hex_87.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_FormsClosure
import Definitions.hex_27.hex_ad.Def_GroundTheory_AutomorphicForms_L2LocalComponents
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


