-- Prove2me | Definitions.hex_a3.hex_a9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensOp
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensOp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T00:44:39.513478+00:00
-- url     : https://prove2.me/theorems/a3a92494-2716-5e87-8b8d-ddc385221ddc
-- title:
--   Tens Op
-- statement:
--   Definitions and structural lemmas for Tens Op, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/TensOp.lean

import Mathlib
import Definitions.hex_d2.hex_25.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TensSmooth
import Definitions.hex_ab.hex_50.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_ArchBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped InnerProductSpace
namespace UpperTheory.ConvolutionTheory.L1
section General
variable {G Γ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  [MeasurableSpace Γ] [BorelSpace Γ]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
end General
end UpperTheory.ConvolutionTheory.L1


