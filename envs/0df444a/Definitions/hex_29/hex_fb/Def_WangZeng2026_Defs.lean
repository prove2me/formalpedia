-- Prove2me | Definitions.hex_29.hex_fb.Def_WangZeng2026_Defs
-- name    : WangZeng2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T22:55:07.759481+00:00
-- url     : https://prove2.me/theorems/29fb4401-801c-5e35-8daa-72ee14524885
-- title:
--   Digraphs as loopless relations, out-degree inside a set, (d1,d2)-partitions, directed cycles, directed girth, the tournament on Z/(2k+3)
-- statement:
--   A digraph is a relation D on a finite type V; Loopless D: no arc v -> v. outIn D v S = |N+(v) ∩ S|. MinOutGE D S d: every v in S has at least d out-neighbours in S. HasPartition D d1 d2: there is R with R and V \ R nonempty, MinOutGE D R d1 and MinOutGE D (V \ R) d2. IsCycle D g f: g >= 2, f : Fin g -> V injective, arcs f i -> f (i+1) cyclically. Girth D g: a cycle of length g exists and none shorter. tournament k on Fin (2k+3): x -> y iff (y - x) mod (2k+3) is in 1..k+1.
-- source:
--   P. Wang and Q. Zeng, A linear bound for a digraph splitting problem of Alon, arXiv:2612.24977 (2026), Section 1 (notation) and Section 5

import Mathlib

/-!
# Definitions for Wang and Zeng (2026), "A linear bound for a digraph splitting problem of Alon"

arXiv:2612.24977. A digraph on a finite vertex type `V` is a relation `D : V → V → Prop`
(`D u v` means there is an arc `u → v`). The paper's digraphs have no loops (`Loopless D`) and no
parallel arcs, which a relation cannot express anyway; opposite arcs are allowed.

* `outIn D v S`: the number of out-neighbours of `v` in `S`, i.e. `|N⁺(v) ∩ S|`.
* `MinOutGE D S d`: every vertex of `S` has at least `d` out-neighbours in `S`, i.e.
  `δ⁺(D[S]) ≥ d` (for nonempty `S`).
* `HasPartition D d₁ d₂`: a `(d₁, d₂)`-partition `V = R ⊔ B` into nonempty sets with
  `δ⁺(D[R]) ≥ d₁` and `δ⁺(D[B]) ≥ d₂`.
* `IsCycle D g f`: `f : Fin g → V` lists the distinct vertices of a directed cycle of length `g`
  (`g ≥ 2`, with arcs `f i → f (i + 1)` cyclically).
* `Girth D g`: the directed girth of `D` is exactly `g`.
-/

open Finset

namespace WangZeng2026

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `D` has no loops. -/
def Loopless (D : V → V → Prop) : Prop := ∀ v, ¬ D v v

/-- `|N⁺(v) ∩ S|`. -/
def outIn (D : V → V → Prop) [DecidableRel D] (v : V) (S : Finset V) : ℕ :=
  (S.filter (fun w => D v w)).card

/-- `δ⁺(D[S]) ≥ d`: every vertex of `S` has at least `d` out-neighbours inside `S`. -/
def MinOutGE (D : V → V → Prop) [DecidableRel D] (S : Finset V) (d : ℕ) : Prop :=
  ∀ v ∈ S, d ≤ outIn D v S

/-- A `(d₁, d₂)`-partition: `V = R ⊔ B` with `R`, `B` nonempty, `δ⁺(D[R]) ≥ d₁`,
`δ⁺(D[B]) ≥ d₂`. -/
def HasPartition (D : V → V → Prop) [DecidableRel D] (d₁ d₂ : ℕ) : Prop :=
  ∃ R : Finset V, R.Nonempty ∧ (univ \ R).Nonempty ∧ MinOutGE D R d₁ ∧ MinOutGE D (univ \ R) d₂

/-- `f` lists the vertices of a directed cycle of length `g`. -/
def IsCycle (D : V → V → Prop) (g : ℕ) (f : Fin g → V) : Prop :=
  2 ≤ g ∧ Function.Injective f ∧ ∀ i : Fin g, D (f i) (f (finRotate g i))

/-- The directed girth of `D` is exactly `g`: there is a cycle of length `g` and none shorter. -/
def Girth (D : V → V → Prop) (g : ℕ) : Prop :=
  (∃ f : Fin g → V, IsCycle D g f) ∧ ∀ h < g, ∀ f : Fin h → V, ¬ IsCycle D h f

/-- The tournament on `Fin (2k+3) = ℤ/(2k+3)ℤ` (`Fin` subtraction is mod `2k+3`) in which `x`
sends arcs to `x + 1, …, x + k + 1`. -/
def tournament (k : ℕ) (x y : Fin (2 * k + 3)) : Prop :=
  (y - x).val ∈ Icc 1 (k + 1)

instance (k : ℕ) : DecidableRel (tournament k) := fun x y => by
  unfold tournament; infer_instance

end WangZeng2026


