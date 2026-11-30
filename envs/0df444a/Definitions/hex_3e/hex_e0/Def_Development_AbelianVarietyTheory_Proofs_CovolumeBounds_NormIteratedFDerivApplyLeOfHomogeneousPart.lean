-- Prove2me | Definitions.hex_3e.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NormIteratedFDerivApplyLeOfHomogeneousPart
-- name    : Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NormIteratedFDerivApplyLeOfHomogeneousPart
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:30:17.154197+00:00
-- url     : https://prove2.me/theorems/3ee00af1-786b-46c6-8426-60f332df6907
-- title:
--   Norm Iterated FDeriv Apply Le Of Homogeneous Part
-- statement:
--   Definitions and structural lemmas for Norm Iterated FDeriv Apply Le Of Homogeneous Part, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/NormIteratedFDerivApplyLeOfHomogeneousPart.lean

import Mathlib
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Metric Set
open scoped Nat ContDiff
namespace GlobalTheory.SCV
section Polarisation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {𝕜 E V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
end Polarisation
section OpNorm
variable {ι 𝕜 E V : Type*} [Fintype ι] [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
end OpNorm
section Homogeneous
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V]
noncomputable def homogeneousPart (c : ℕ) (F : E → V) (a : E) (v : E) : V :=
  (c ! : ℂ)⁻¹ • iteratedFDeriv ℂ c F a (fun _ => v)
variable [FiniteDimensional ℂ E] [CompleteSpace V]
end Homogeneous
end GlobalTheory.SCV


