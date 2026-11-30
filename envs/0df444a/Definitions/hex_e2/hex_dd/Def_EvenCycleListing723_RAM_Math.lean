-- Prove2me | Definitions.hex_e2.hex_dd.Def_EvenCycleListing723_RAM_Math
-- name    : EvenCycleListing723_RAM_Math
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:26:58.132027+00:00
-- url     : https://prove2.me/theorems/e2dd6c2c-b619-48ea-aadb-fd434537dc3f
-- title:
--   Layered graph of one color-coding round
-- statement:
--   For a coloring family $F$, row $c$, alive set $A$ and root $u$: layer values (color $+1$ on the ball of radius $k$, colors $0$ and $s-1$ only next to $u$), layered edges, survivors of backward pruning, completions, full layered paths, colorfulness and the first-row predicate; the perfect-family property.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_89.hex_8c.Def_EvenCycleListing723_RAM_Ctx
import Definitions.hex_f7.hex_75.Def_EvenCycleListing723_Main_Procedure

set_option autoImplicit false

/-!
# The mathematics of one round of the listing program

Everything here is independent of the light language.  `F : ℕ → ℕ → ℕ` is a coloring family
(row `ci`, vertex `v` ↦ color in `[0, s)`), `A` the alive set, `u` the root.
-/

namespace ECL.M
open EvenCycleListing723.Main

variable {n : ℕ} (G : SimpleGraph (Fin n)) (kk : ℕ)

/-- Least `L` with `n ≤ 2^L`. -/
def Lof (n : ℕ) : ℕ := Nat.clog 2 n

/-- Size of the coloring family. -/
def NFof (kk n : ℕ) : ℕ := Lof n ^ (sC kk - 1) * sC kk ^ (2 ^ (sC kk - 1))

/-- A perfect family: every sequence of `s` distinct vertices is colored `0, 1, …, s-1` by some row. -/
def Perfect (NF : ℕ) (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ xs : List (Fin n), xs.length = sC kk → xs.Nodup →
    ∃ ci < NF, ∀ i (h : i < xs.length), F ci (xs[i]).val = i

variable (F : ℕ → ℕ → ℕ) (ci : ℕ) (A : Finset (Fin n)) (u : Fin n)

/-- Layer value: color + 1 for valid vertices of the ball of radius `k` other than `u`
(colors `0` and `s-1` only next to `u`), and `0` otherwise. -/
noncomputable def layv (y : Fin n) : ℕ := by
  classical
  exact if y ∈ ball G A u kk ∧ y ≠ u then
    (if (F ci y.val = 0 ∨ F ci y.val = sC kk - 1) ∧ ¬ G.Adj u y then 0 else F ci y.val + 1)
  else 0

/-- Edges of the layered graph: BFS edges going from layer value `i ≥ 1` to `i + 1`. -/
def ledge (x y : Fin n) : Prop :=
  x ∈ ball G A u kk ∧ y ∈ ball G A u kk ∧ (x ∈ ball G A u (kk - 1) ∨ y ∈ ball G A u (kk - 1)) ∧
    G.Adj x y ∧ 1 ≤ layv G kk F ci A u x ∧ layv G kk F ci A u y = layv G kk F ci A u x + 1

/-- `Sv t y`: from `y` (layer value `s - t`) there is a layered path to the last layer. -/
def Sv : ℕ → Fin n → Prop
  | 0, y => layv G kk F ci A u y = sC kk
  | t + 1, y => layv G kk F ci A u y + (t + 1) = sC kk ∧ 1 ≤ layv G kk F ci A u y ∧
      ∃ z, ledge G kk F ci A u y z ∧ Sv t z

/-- Survivors of the backward pruning. -/
def surv (y : Fin n) : Prop := ∃ t, Sv G kk F ci A u t y

/-- The out-neighbours kept for the depth-first search. -/
noncomputable def outSet (x : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun y => ledge G kk F ci A u x y ∧ surv G kk F ci A u y

/-- `q` is a completion starting at its head: a layered path to the last layer. -/
def IsComp (q : List (Fin n)) : Prop :=
  ∃ x, q.head? = some x ∧ q.length + layv G kk F ci A u x = sC kk + 1 ∧
    List.IsChain (ledge G kk F ci A u) q

/-- Complete layered paths: completions starting in the first layer. -/
def IsFull (q : List (Fin n)) : Prop :=
  ∃ x, q.head? = some x ∧ layv G kk F ci A u x = 1 ∧ IsComp G kk F ci A u q

/-- `q` (the path without the root) is colorful in row `c'`, in one of its two directions. -/
def colorful (c' : ℕ) (q : List (Fin n)) : Prop :=
  (∀ i (h : i < q.length), F c' (q[i]).val = i) ∨
    (∀ i (h : i < q.length), F c' (q[i]).val + i + 1 = q.length)

/-- No earlier row makes `q` colorful. -/
def isFirst (q : List (Fin n)) : Prop := ∀ c' < ci, ¬ colorful F c' q

end ECL.M


