-- Prove2me | Definitions.hex_30.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagFirstApply
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T09:51:28.218971+00:00
-- url     : https://prove2.me/theorems/30c5c522-73f1-4b5d-bdf0-1c2d3c58e3ad
-- title:
--   Diag First Apply
-- statement:
--   Definitions and structural lemmas for Diag First Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagFirstApply.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.JacBlock₂
open scoped Matrix
variable {k : Type} [Field k]
def blk {d : ℕ} (i : Fin d) : ℕ := if i.1 = 0 then 0 else if i.1 + 1 = d then 2 else 1
def IsUnipStd {d : ℕ} (u : GL (Fin d) k) : Prop :=
  (∀ i, u.1 i i = 1) ∧ ∀ i j, i ≠ j → ¬ blk i < blk j → u.1 i j = 0
def diagFirst {d : ℕ} (x : kˣ) : GL (Fin d) k where
  val := Matrix.diagonal fun i => if i.1 = 0 then (x : k) else 1
  inv := Matrix.diagonal fun i => if i.1 = 0 then ((x⁻¹ : kˣ) : k) else 1
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; split_ifs <;> simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext i; split_ifs <;> simp
end GlobalTheory.JacBlock₂


