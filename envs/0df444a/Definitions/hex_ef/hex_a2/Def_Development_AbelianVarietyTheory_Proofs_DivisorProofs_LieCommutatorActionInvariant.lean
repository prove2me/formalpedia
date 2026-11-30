-- Prove2me | Definitions.hex_ef.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieCommutatorActionInvariant
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T18:53:34.154921+00:00
-- url     : https://prove2.me/theorems/efa2f9ca-1758-4251-8d30-0b45a5fbd541
-- title:
--   Lie Commutator Action Invariant
-- statement:
--   Definitions and structural lemmas for Lie Commutator Action Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieCommutatorActionInvariant.lean

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.BranchTop
open Formalism.BasicNotions.TH
variable {R S : ℕ}
def lowP (r₀ : Fin R) (s₀ : Fin S) : Ix R S → Ix R S → Prop
  | .inl i, .inl k => i ≠ r₀ ∧ k = r₀
  | .inr j, .inr k => j ≠ s₀ ∧ k = s₀
  | _, _ => False
def raiseP (r₀ : Fin R) (s₀ : Fin S) : Ix R S → Ix R S → Prop
  | .inl i, .inl k => i = r₀ ∧ k ≠ r₀
  | .inr j, .inr k => j = s₀ ∧ k ≠ s₀
  | _, _ => False
def leviP (r₀ : Fin R) (s₀ : Fin S) : Ix R S → Ix R S → Prop
  | .inl i, .inl k => (i = r₀ ↔ k = r₀)
  | .inr j, .inr k => (j = s₀ ↔ k = s₀)
  | _, _ => False
def Supp (P : Ix R S → Ix R S → Prop) (X : Mat R S) : Prop := ∀ a b, ¬ P a b → X a b = 0
variable (r₀ : Fin R) (s₀ : Fin S)
section Mod
variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
def subQ (act : ι → Mat R S →ₗ[ℂ] Module.End ℂ V) (Q : Mat R S → Prop) (M : Submodule ℂ V) :
    Submodule ℂ V :=
  M ⊓ ⨅ (w : ι) (X : Mat R S) (_ : Q X), M.comap (act w X)
end Mod
section Main
variable {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℂ V]
end Main
end GlobalTheory.BranchTop


