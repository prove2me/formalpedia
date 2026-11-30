-- Prove2me | Definitions.hex_cc.hex_49.Def_B66P0611
-- name    : B66P0611
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:21:24.47728+00:00
-- url     : https://prove2.me/theorems/cc496b37-e7c6-55c4-8d87-3b697dbf4fe9
-- title:
--   Subcube incidence rows, parity covers and rank-preserving traces
-- statement:
--   A subcube fixes any subset of b Boolean coordinates, including none. A trace starts at the empty prefix, expands only previously retained representatives, and preserves the child-row span.
-- source:
--   Formalized research result, inventory entry P06-11.

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace ExplicitSubcubeParity

abbrev F2 := ZMod 2

/-- A subcube is a partial Boolean assignment; `none` is a free coordinate. -/
abbrev Cube (b : ℕ) := Fin b → Option Bool
abbrev Row (K : ℕ) := Option (Fin K) → F2

abbrev Assignment (b : ℕ) := Fin b → Bool

/-- A Boolean point belongs to a partial assignment when it agrees with
every specified coordinate. -/
def fits {b : ℕ} (c : Cube b) (x : Assignment b) (t : ℕ) := ∀ i : Fin b, i.val<t → c i=none ∨ c i=some (x i)

/-- The indicator of membership in a supplied subcube. -/
noncomputable def cubeIndicator {b : ℕ} (c : Cube b) (x : Assignment b) : F2 := by
  classical exact if fits c x b then 1 else 0

/-- A parity cover assigns F₂-weights to the listed cubes and has value one
at every Boolean assignment. -/
def parityCover {b K : ℕ} (cubes : Fin K → Cube b) (weight : Fin K → F2) : Prop :=
  ∀ x, ∑ j, weight j * cubeIndicator (cubes j) x = 1

/-- A short odd witness has odd cardinality and meets every supplied cube
an even number of times. -/
def shortWitness {b K : ℕ} (cubes : Fin K → Cube b) (points : Finset (Assignment b)) : Prop :=
  points.card ≤ K + 1 ∧ points.card % 2 = 1 ∧
    ∀ j, ∑ x ∈ points, cubeIndicator (cubes j) x = 0
noncomputable def row {b K : ℕ} (C : Fin K → Cube b) (t : ℕ) (x : Assignment b) : Row K := by
  classical exact fun j => match j with | none => 1 | some k => if fits (C k) x t then 1 else 0
def kids {b : ℕ} (B : Finset (Assignment b)) (i : Fin b) := B.biUnion fun x => {Function.update x i false,Function.update x i true}
def rowSpan {b K : ℕ} (C : Fin K → Cube b) (t : ℕ) (B : Finset (Assignment b)) :=
  Submodule.span F2 (row C t '' (B : Set (Assignment b)))
/-- Trace explicitly restricts each elimination to children of actual retained assignments. -/
inductive Trace {b K : ℕ} (C : Fin K → Cube b) : ℕ → Finset (Assignment b) → Prop where
  | root : Trace C 0 {fun _ => false}
  | step {t B E} (prev : Trace C t B) (ht : t<b) (parent : E⊆kids B ⟨t,ht⟩)
      (cap : E.card≤K+1) (basis : rowSpan C (t+1) E=rowSpan C (t+1) (kids B ⟨t,ht⟩)) : Trace C (t+1) E

end ExplicitSubcubeParity


