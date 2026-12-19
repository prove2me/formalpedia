-- Prove2me | Definitions.hex_3e.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandsSpan
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_SummandsSpan
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T00:33:07.008481+00:00
-- url     : https://prove2.me/theorems/3ef21ec9-3c7e-5646-b639-f3d2ad7480a1
-- title:
--   Summands Span
-- statement:
--   Definitions and structural lemmas for Summands Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/PowerSumTraces/SummandsSpan.lean

import Definitions.hex_0f.hex_c5.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CuspidalMultiplicityOneTotallyComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C
section Generic
variable {G H : Type*} [Group G] [TopologicalSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (π : UnitaryRep G H) (W : Submodule ℂ H) [CompleteSpace W]
  (hWi : π.IsInvariant W)
end Generic


