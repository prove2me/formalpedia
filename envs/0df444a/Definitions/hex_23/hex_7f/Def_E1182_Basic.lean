-- Prove2me | Definitions.hex_23.hex_7f.Def_E1182_Basic
-- name    : E1182_Basic
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:56:30.823273+00:00
-- url     : https://prove2.me/theorems/237f9ff0-2aeb-5672-9857-9875d5dc0534
-- title:
--   Definitions from Basic: F, IsTriangleGood, RamseySet, bip, cyc, graphRamsey
-- statement:
--   Definitions used in the formal proof of Erdos Problem 1182: `F`, `IsTriangleGood`, `RamseySet`, `bip`, `cyc`, `graphRamsey`. Each is stated in Lean exactly as in the source repository.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Basic.lean

import Mathlib

open Finset

namespace Erdos1182

/-- The two-colour graph Ramsey number, as in formal-conjectures: the least `n` such that every
graph `C` on `Fin n` contains `G` or has `H` in its complement. -/
noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

/-- `G` on `n` vertices is good (`3`-good in [BEFRS80]) if `R(K₃, G) = 2n - 1`. -/
def IsTriangleGood {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  graphRamsey (⊤ : SimpleGraph (Fin 3)) G = 2 * n - 1

/-- `F n`: the largest `q ≤ n.choose 2` such that every connected graph on `n` vertices with at
most `q` edges is good. -/
noncomputable def F (n : ℕ) : ℕ :=
  sSup {q : ℕ | q ≤ n.choose 2 ∧
    ∀ G : SimpleGraph (Fin n), G.Connected → G.edgeSet.ncard ≤ q → IsTriangleGood G}

/-- The set whose infimum is `R(K₃, G)`. -/
def RamseySet {n : ℕ} (G : SimpleGraph (Fin n)) : Set ℕ :=
  { N : ℕ | ∀ (C : SimpleGraph (Fin N)), (⊤ : SimpleGraph (Fin 3)).IsContained C ∨
    G.IsContained Cᶜ }

/-- The complete bipartite colouring of `Fin N` with sides `{v < n - 1}` and `{v ≥ n - 1}`. -/
def bip (n N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := (u.val < n - 1) ≠ (v.val < n - 1)
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

section Tree

variable {V : Type*} {T : SimpleGraph V}

end Tree

/-- The cycle `C_N` on `Fin N`, written with linear arithmetic only. -/
def cyc (N : ℕ) : SimpleGraph (Fin N) where
  Adj u v := u.val + 1 = v.val ∨ v.val + 1 = u.val ∨ (u.val = 0 ∧ v.val + 1 = N ∧ 1 < v.val) ∨
    (v.val = 0 ∧ u.val + 1 = N ∧ 1 < u.val)
  symm := ⟨fun _ _ h => by lia⟩
  loopless := ⟨fun _ h => by lia⟩

end Erdos1182


