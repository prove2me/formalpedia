-- Prove2me | Definitions.hex_6c.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorActionIsLieAction
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T10:21:50.813576+00:00
-- url     : https://prove2.me/theorems/6c7724e7-d701-5a8f-b7b9-c0aabf2abe4e
-- title:
--   Tensor Action Is Lie Action
-- statement:
--   Definitions and structural lemmas for Tensor Action Is Lie Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorActionIsLieAction.lean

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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
namespace GlobalTheory.SteepMult.TLie
variable {R S : ℕ}
variable {W : Type} [AddCommGroup W] [Module ℂ W]
def ptOp (k : ℕ) (A : Module.End ℂ W) : Module.End ℂ ((Fin k → NC R S) → W) :=
  LinearMap.pi (fun g => A ∘ₗ LinearMap.proj g)
end GlobalTheory.SteepMult.TLie


