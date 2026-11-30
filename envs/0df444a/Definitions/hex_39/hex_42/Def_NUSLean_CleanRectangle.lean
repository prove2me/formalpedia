-- Prove2me | Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
-- name    : NUSLean_CleanRectangle
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T22:49:21.26659+00:00
-- url     : https://prove2.me/theorems/3942ded3-004c-4288-9fa2-ad4f8ec5ade0
-- title:
--   Clean Rectangle
-- statement:
--   Definitions and structural lemmas for Clean Rectangle, from Xinjie He (xinjiegit/ben_27_formalization; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Near-quadratic lower bound for sets in F_p with no unique sum development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
set_option autoImplicit false
namespace NUS
open Finset Matrix
open scoped RealInnerProductSpace
section NearUnimodular
def NearUni {κ : Type*} (v : κ → ℤ) : Prop :=
  (∀ c, v c = 1 ∨ v c = 0 ∨ v c = -1) ∧
    (∀ c c', v c = 1 → v c' = 1 → c = c') ∧
    ∀ c c', v c = -1 → v c' = -1 → c = c'
def isub {α : Type*} [DecidableEq α] (a b : α) : α → ℤ :=
  Pi.single a 1 - Pi.single b 1
end NearUnimodular
namespace MinimalNUS
variable {p n : ℕ}
def rectangle (X Y : Finset (Fin n)) : Set (Sym2 (Fin n)) :=
  {t | ∃ i ∈ X, ∃ j ∈ Y, t = s(i, j)}
end MinimalNUS
end NUS


