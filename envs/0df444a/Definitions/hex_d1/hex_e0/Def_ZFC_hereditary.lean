-- Prove2me | Definitions.hex_d1.hex_e0.Def_ZFC_hereditary
-- name    : ZFC_hereditary
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:43:31.245292+00:00
-- url     : https://prove2.me/theorems/d1e05f57-6af4-4712-b8b0-a5ff31410067
-- title:
--   Hereditary properties of ZFC sets
-- statement:
--   **Hereditary properties**: `Hereditarily p x` asserts that $p$ holds of $x$ and of every set in the transitive closure of $x$, defined by well-founded recursion on membership (using the model's `WellFoundedRelation` instance), with the unfolding lemma and the accessors `Hereditarily.self` and `Hereditarily.mem`.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean

import Definitions.hex_67.hex_81.Def_ZFC_core

/-!
# Hereditary properties of ZFC sets

Transplanted verbatim from `Mathlib/SetTheory/ZFC/Basic.lean`
(mathlib4, commit 2dc7c52a612156bc7b283c0c429483a9529a5d29), with every declaration placed in the mission
namespace `ZFC` (Mathlib's own `ZFSet` namespace is deliberately not imported
by mission files).
-/

universe u

namespace ZFC

/-- Given a predicate `p` on ZFC sets. `Hereditarily p x` means that `x` has property `p` and the
members of `x` are all `Hereditarily p`. -/
def Hereditarily (p : ZFC → Prop) (x : ZFC) : Prop :=
  p x ∧ ∀ y ∈ x, Hereditarily p y
termination_by x

section Hereditarily

variable {p : ZFC.{u} → Prop} {x y : ZFC.{u}}

theorem hereditarily_iff : Hereditarily p x ↔ p x ∧ ∀ y ∈ x, Hereditarily p y := by
  rw [← Hereditarily]

alias ⟨Hereditarily.def, _⟩ := hereditarily_iff

theorem Hereditarily.self (h : x.Hereditarily p) : p x :=
  h.def.1

theorem Hereditarily.mem (h : x.Hereditarily p) (hy : y ∈ x) : y.Hereditarily p :=
  h.def.2 _ hy

end Hereditarily

end ZFC


