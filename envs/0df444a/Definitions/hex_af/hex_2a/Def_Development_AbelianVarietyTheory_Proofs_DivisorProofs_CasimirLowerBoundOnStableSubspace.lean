-- Prove2me | Definitions.hex_af.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLowerBoundOnStableSubspace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasimirLowerBoundOnStableSubspace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T11:04:46.175502+00:00
-- url     : https://prove2.me/theorems/af2a4f21-a616-5ed9-8a87-0bfe63ffc704
-- title:
--   Casimir Lower Bound On Stable Subspace
-- statement:
--   Definitions and structural lemmas for Casimir Lower Bound On Stable Subspace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CasimirLowerBoundOnStableSubspace.lean

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult GlobalTheory.TensorHW GlobalTheory.BlockReps
noncomputable section
namespace GlobalTheory.CasimirBound
variable {R S : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  {actW : Mat R S →ₗ[ℂ] Module.End ℂ W} {B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ}
end GlobalTheory.CasimirBound


