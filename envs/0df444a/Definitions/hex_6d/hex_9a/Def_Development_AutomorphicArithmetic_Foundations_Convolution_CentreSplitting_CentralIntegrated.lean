-- Prove2me | Definitions.hex_6d.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CentralIntegrated
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_CentralIntegrated
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T01:56:45.875261+00:00
-- url     : https://prove2.me/theorems/6d9a2dd6-4921-5987-a2e4-b1df0dd17df7
-- title:
--   Central Integrated
-- statement:
--   Definitions and structural lemmas for Central Integrated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/CentreSplitting/CentralIntegrated.lean

import Definitions.hex_03.hex_77.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_DefsObj
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Definitions.hex_54.hex_3f.Def_GroundTheory_AutomorphicForms_L2LocalComponents_CenterCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField
open GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped TensorProduct
namespace UpperTheory.ConvolutionTheory.Dp
attribute [local instance 100] LieRing.ofAssociativeRing
section General
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸} (h : IsExpLieAlgebra G 𝔤) [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (π : BanachRep G E)
end General
end UpperTheory.ConvolutionTheory.Dp


