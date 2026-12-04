-- Prove2me | Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T15:57:56.113016+00:00
-- url     : https://prove2.me/theorems/6c02d8fb-ed8e-509a-924e-f65021f63ca6
-- title:
--   Grid Invariance Of Rank One Two
-- statement:
--   Definitions and structural lemmas for Grid Invariance Of Rank One Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
namespace GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]
def Keeps (P : W → Prop) (f : Module.End ℚ W) : Prop := ∀ x, P x → P (f x)
variable {N : ℕ} {D : ℕ → ℕ → Module.End ℚ W}
def PZ (N : ℕ) (D : ℕ → ℕ → Module.End ℚ W) (k : ℕ) (x : W) : Prop :=
  (∀ c < N, D c c x = 0) ∧ D k (k + 1) x = 0
end GlobalTheory.LeviCut.GridProof


