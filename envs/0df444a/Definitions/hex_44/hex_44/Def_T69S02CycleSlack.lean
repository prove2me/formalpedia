-- Prove2me | Definitions.hex_44.hex_44.Def_T69S02CycleSlack
-- name    : T69S02CycleSlack
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:07:56.944046+00:00
-- url     : https://prove2.me/theorems/4444faef-b870-53f3-8f1d-d100a266d20b
-- title:
--   Finite difference-constraint graphs with uniform relaxation
-- statement:
--   A graph has finitely many vertices and indexed directed edges, real thresholds, and Boolean relaxability flags. A simple cycle consists of a positive finite cyclic sequence of edges with pairwise distinct vertices. Feasible means that a real potential satisfies every constraint with the same nonnegative slack applied only to relaxable edges. The formal theorem separately handles positive hard cycles and the exact least feasible slack.
-- source:
--   S02 candidate event S02:318; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

namespace CycleSlack

structure Graph (n m : ℕ) where
  source : Fin m → Fin n
  target : Fin m → Fin n
  threshold : Fin m → ℝ
  relaxable : Fin m → Bool

def nextIndex {length : ℕ} (positive : 0 < length) (i : Fin length) : Fin length :=
  ⟨(i.val + 1) % length, Nat.mod_lt _ positive⟩

structure SimpleCycle {n m : ℕ} (g : Graph n m) where
  length : ℕ
  positive : 0 < length
  vertex : Fin length → Fin n
  edge : Fin length → Fin m
  source_matches : ∀ i, g.source (edge i) = vertex i
  target_matches : ∀ i, g.target (edge i) = vertex (nextIndex positive i)
  distinct_vertices : Function.Injective vertex

noncomputable def cycleWeight {n m : ℕ} {g : Graph n m} (c : SimpleCycle g) : ℝ :=
  ∑ i : Fin c.length, g.threshold (c.edge i)

def relaxedCount {n m : ℕ} {g : Graph n m} (c : SimpleCycle g) : ℕ :=
  ∑ i : Fin c.length, if g.relaxable (c.edge i) then 1 else 0

def Feasible {n m : ℕ} (g : Graph n m) (slack : ℝ) : Prop :=
  ∃ potential : Fin n → ℝ, ∀ e : Fin m,
    potential (g.target e) ≥ potential (g.source e) + g.threshold e -
      (if g.relaxable e then slack else 0)

end CycleSlack


