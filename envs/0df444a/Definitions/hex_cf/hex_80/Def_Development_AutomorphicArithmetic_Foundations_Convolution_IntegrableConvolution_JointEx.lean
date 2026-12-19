-- Prove2me | Definitions.hex_cf.hex_80.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_JointEx
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_JointEx
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T00:42:38.355419+00:00
-- url     : https://prove2.me/theorems/cf80dbdd-e19e-5a60-8fa1-646087044309
-- title:
--   Joint Ex
-- statement:
--   Definitions and structural lemmas for Joint Ex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/IntegrableConvolution/JointEx.lean

import Mathlib
import Definitions.hex_6b.hex_e2.Def_GroundTheory_AutomorphicForms_CompactSelfAdjoint
import Definitions.hex_9c.hex_4a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_TrDefs
import Definitions.hex_63.hex_7c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_CutIrr
import Definitions.hex_29.hex_91.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_JointNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.Automorphic UpperTheory.ConvolutionTheory.C
namespace UpperTheory.ConvolutionTheory.L1
section
variable {Γ G H : Type} [Group Γ] [TopologicalSpace Γ] [Group G] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {π : UnitaryRep Γ H} {V : Submodule ℂ H} {m : ℕ}
  {ι : Fin (m + 1) → G →* Γ} {E : H →L[ℂ] H} {A : Fin (m + 1) → H →L[ℂ] H} {U : H ≃ₗᵢ[ℂ] H}
end
end UpperTheory.ConvolutionTheory.L1


