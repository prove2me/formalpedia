-- Prove2me | Definitions.hex_bd.hex_02.Def_E128_Slab
-- name    : E128_Slab
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:45:13.853454+00:00
-- url     : https://prove2.me/theorems/bd028bf6-7473-5220-82f8-a9f234bfd5e1
-- title:
--   Definitions from Slab: B, Indep, IsInducedC5, U, cand, cyc, e5, edgeW, eps, fold, merged, nbrs, pos
-- statement:
--   Definitions used in the formal proof of Erdos Problem 128: `B`, `Indep`, `IsInducedC5`, `U`, `cand`, `cyc`, `e5`, `edgeW`, `eps`, `fold`, `merged`, `nbrs`, `pos`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem128/Erdos128/Slab.lean

import Mathlib

namespace Erdos128.Slab

open Finset

noncomputable section

/-- A set of positions with no two cyclically consecutive ones. -/
def Indep (S : Finset (Fin 5)) : Prop := ∀ j : Fin 5, ¬ (j ∈ S ∧ j + 1 ∈ S)

/-- The positions `k` such that every element of `S` is a cycle-neighbour `k ± 1` of `k`. -/
def cand (S : Finset (Fin 5)) : Finset (Fin 5) :=
  univ.filter fun k => ∀ j ∈ S, j = k - 1 ∨ j = k + 1

/-- The position a vertex with cycle-neighbourhood `S` folds to, given the target `i`. It
prefers `i`, then `i + 2`. -/
def pos (S : Finset (Fin 5)) (i : Fin 5) : Fin 5 :=
  if i ∈ cand S then i else if i + 2 ∈ cand S then i + 2 else if i + 1 ∈ cand S then i + 1
  else if i + 3 ∈ cand S then i + 3 else i + 4

/-- Edge weight of a weighting of `C₅`. -/
def e5 (z : Fin 5 → ℝ) : ℝ := ∑ j, z j * z (j + 1)

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edge weight `e(y) = ∑_{uv ∈ E} y_u y_v` (each edge once). -/
def edgeW (y : V → ℝ) : ℝ := (∑ u, ∑ v, if G.Adj u v then y u * y v else 0) / 2

/-- `c` is an induced 5-cycle `c 0 – c 1 – c 2 – c 3 – c 4 – c 0`. -/
structure IsInducedC5 (c : Fin 5 → V) : Prop where
  inj : Function.Injective c
  adj : ∀ i j, G.Adj (c i) (c j) ↔ (j = i + 1 ∨ i = j + 1)

variable (c : Fin 5 → V)

/-- The vertices of the cycle. -/
def cyc : Finset V := univ.image c

/-- The positions of the cycle-neighbours of `v`. -/
def nbrs (v : V) : Finset (Fin 5) := univ.filter fun j => G.Adj v (c j)

/-- Vertices outside the cycle with at most one neighbour on it. -/
def U : Finset V := univ.filter fun v => v ∉ cyc c ∧ (nbrs G c v).card ≤ 1

/-- `ε = x(U)`. -/
def eps (x : V → ℝ) : ℝ := ∑ v ∈ U G c, x v

/-- `B = ∑ x_u x_v` over ordered pairs with `u ∈ U`, `v ∉ C`, `u ~ v`. -/
def B (x : V → ℝ) : ℝ := ∑ u, ∑ v, if u ∈ U G c ∧ v ∉ cyc c ∧ G.Adj u v then x u * x v else 0

/-- The folding onto `C₅` for target position `i`. -/
noncomputable def fold (i : Fin 5) (v : V) : Fin 5 :=
  if v ∈ cyc c then Function.invFun c v else pos (nbrs G c v) i

variable {G c}

/-- Folded weights for target `i`. -/
noncomputable def merged (x : V → ℝ) (i j : Fin 5) : ℝ :=
  ∑ v, if fold G c i v = j then x v else 0

end

end Erdos128.Slab


