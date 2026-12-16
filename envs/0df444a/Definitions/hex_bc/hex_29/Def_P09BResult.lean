-- Prove2me | Definitions.hex_bc.hex_29.Def_P09BResult
-- name    : P09BResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:25:58.017856+00:00
-- url     : https://prove2.me/theorems/bc299d4d-39b6-5522-929d-2dc4dadd0d15
-- title:
--   Greedy affine frontiers and deterministic layered states
-- statement:
--   Bits are binary-field elements. The residual map zeros unread inputs and consumed output rows. A diagram has one initial state, deterministic next-state dependence on current state and bit, and a final answer determined by the final state.
-- source:
--   P09, affine pullback, 20261206T132815Z.

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max

namespace RankPullback
open Finset
abbrev F := ZMod 2
abbrev Bits (n : ℕ) := Fin n → F
variable {n m : ℕ}
/-- An ordered diagram labeled by its state on every input. The conditions
are single initial state, deterministic per-bit transitions and a state-only output. -/
def Diagram (n W : ℕ) (f : Bits n → Bool) :=
  ∃ s : ℕ → Bits n → Fin W, (∀ x y, s 0 x = s 0 y) ∧
  (∀ (i : Fin n) x y, s i.val x = s i.val y → x i = y i → s (i.val+1) x = s (i.val+1) y) ∧
  ∀ x y, s n x = s n y → f x = f y

def front (k : ℕ) : Bits n →ₗ[F] Bits n where
  toFun x i := if i.val < k then x i else 0
  map_add' x y := by funext i;by_cases h : i.val<k <;> simp [h]
  map_smul' a x := by funext i;by_cases h : i.val<k <;> simp [h]

def back (k : ℕ) : Bits m →ₗ[F] Bits m where
  toFun x i := if i.val < k then 0 else x i
  map_add' x y := by funext i;by_cases h : i.val<k <;> simp [h]
  map_smul' a x := by funext i;by_cases h : i.val<k <;> simp [h]

def Ready (A : Bits n →ₗ[F] Bits m) (k d : ℕ) :=
  ∀ i : Fin m, i.val < d → ∀ x, A (front k x) i = A x i

/-- Longest old-order prefix independent of the unread bits. -/
noncomputable def consumed (A : Bits n →ₗ[F] Bits m) (k : ℕ) := by
  classical
  exact ((range (m+1)).filter (Ready A k)).sup id

noncomputable def residual (A : Bits n →ₗ[F] Bits m) (k : ℕ) :=
  (back (consumed A k)).comp (A.comp (front k))

def Transfer := ∀ (n m W r : ℕ) (A : Bits n →ₗ[F] Bits m) (c : Bits m) (f : Bits m → Bool),
  Diagram m W f → (∀ k, k≤n → Module.finrank F (residual A k).range ≤ r) →
  Diagram n (W*2^r) (fun x => f (A x + c))
end RankPullback


