-- Prove2me | Definitions.hex_5c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusOldformTraceToGammaZero
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_NebentypusOldformTraceToGammaZero
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:55:38.061897+00:00
-- url     : https://prove2.me/theorems/5c955658-b82d-5371-a568-74eac135b739
-- title:
--   Nebentypus Oldform Trace To Gamma Zero
-- statement:
--   Definitions and structural lemmas for Nebentypus Oldform Trace To Gamma Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NebentypusOldformTraceToGammaZero.lean

import Mathlib
import Definitions.hex_fe.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SlashToGLSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold
noncomputable section
namespace GlobalTheory.HeckeFamilyMatrices.TrOld
def rep (N l : ℕ) (a b : ℤ) (h : (l : ℤ) * b - N * a = 1) : Option (Fin l) → SL(2, ℤ)
  | none => 1
  | some j => gaOld N l a b h j
def sig (l : ℕ) [NeZero l] (x : SL(2, ℤ)) : Option (Fin l) :=
  if (l : ℤ) ∣ mat x 1 0 then none
  else some ⟨(((mat x 1 1 : ℤ) : ZMod l) * ((mat x 1 0 : ℤ) : ZMod l)⁻¹).val, ZMod.val_lt _⟩
section
variable {N l : ℕ} {a b : ℤ} {h : (l : ℤ) * b - N * a = 1}
end
end GlobalTheory.HeckeFamilyMatrices.TrOld


