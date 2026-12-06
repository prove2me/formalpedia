-- Prove2me | Definitions.hex_41.hex_f3.Def_Tile_MRW20_Count_Capacity
-- name    : Tile_MRW20_Count_Capacity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:09:28.144692+00:00
-- url     : https://prove2.me/theorems/41f3be80-e6b6-4339-8ad6-039c8c24af53
-- title:
--   Tile.MRW20.Count.Capacity
-- statement:
--   MRW20 counting: capacity interfaces.
--
--   Definition layer of module `Tile.MRW20.Count.Capacity` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/Count/Capacity.lean

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

namespace Tile

namespace MRW20

open Finset

/-- The width/orientation signature type of B15: label, orientation, width `≤ W`, with the
designated orientation `o₀` forced at width zero. -/
def Signature (L : Type*) (W : ℕ) (o₀ : Bool) :=
  {p : L × Bool × ℕ // p.2.2 ≤ W ∧ (p.2.2 = 0 → p.2.1 = o₀)}

/-- Per label: the pairs `(o, w)` with `w ≤ W` and `w = 0 → o = o₀`, as a finset. -/
def orientWidth (W : ℕ) (o₀ : Bool) : Finset (Bool × ℕ) :=
  ((univ : Finset Bool) ×ˢ range (W + 1)).filter fun p => p.2 = 0 → p.1 = o₀

theorem mem_orientWidth {W : ℕ} {o₀ : Bool} {p : Bool × ℕ} :
    p ∈ orientWidth W o₀ ↔ p.2 ≤ W ∧ (p.2 = 0 → p.1 = o₀) := by
  simp [orientWidth, Nat.lt_succ_iff]

/-- The signature type is a label together with a member of `orientWidth`. -/
def signatureEquiv (L : Type*) (W : ℕ) (o₀ : Bool) :
    Signature L W o₀ ≃ L × {q : Bool × ℕ // q ∈ orientWidth W o₀} where
  toFun p := (p.1.1, ⟨p.1.2, mem_orientWidth.2 p.2⟩)
  invFun q := ⟨(q.1, q.2.1), mem_orientWidth.1 q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance (L : Type*) [Fintype L] (W : ℕ) (o₀ : Bool) :
    Fintype (Signature L W o₀) :=
  Fintype.ofEquiv _ (signatureEquiv L W o₀).symm

end MRW20

end Tile


