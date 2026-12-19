-- Prove2me | Definitions.hex_97.hex_e4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LactCenGen
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LactCenGen
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:02:47.982195+00:00
-- url     : https://prove2.me/theorems/97e478f3-10d2-5624-994c-be1113d419cf
-- title:
--   Lact Cen Gen
-- statement:
--   Definitions and structural lemmas for Lact Cen Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/LactCenGen.lean

import Definitions.hex_6d.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CentralIntegrated
import Definitions.hex_42.hex_46.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_LactSpec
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
namespace UpperTheory.ConvolutionTheory.Dp
end UpperTheory.ConvolutionTheory.Dp


