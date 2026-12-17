-- Prove2me | Definitions.hex_b3.hex_f3.Def_AutobidShopping_PoASets
-- name    : AutobidShopping_PoASets
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:04:23.805007+00:00
-- url     : https://prove2.me/theorems/b3f38c61-675a-5e98-96d3-ae4a920a8732
-- title:
--   Top-k sets, the constructed optimal ranking a_opt and the VCG replacement sets
-- statement:
--   Objects of Section 4 (pp. 13–18) for a ranking $a$.
--
--   1. $S_k(a)$: the items in the first $k$ ranks of $a$.
--   2. $a_{opt}$ (p. 15): all items ranked by true value $v_{ij}$, non-increasing, ties broken in favour of the item that appears earlier in $a$.
--   3. $S_k(a_{-i})$ (pp. 17–18), the optimal top-$k$ set when bidder $i$ is excluded: the first $k$ items of $a$ after deleting bidder $i$'s items (all of them if fewer than $k$ remain).
--   4. $R_k(i)=S_k(a_{-i})\setminus S_k(a)$, the replacement items (p. 18).
--
--   **Formalization Note** $a_{opt}$ is built with `Tuple.sort`, which sorts lexicographically by (value reversed, rank in $a$) and so breaks value ties exactly by the order in $a$. When ties in the bids make several top-$k$ sets optimal for $b_{-i}$, all have the same bid sum; the one fixed here (deleting $i$'s items from $a$) is a declared reading of the paper's "the optimal set".
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Section 4, pp. 13, 15–18

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model

namespace AutobidShopping

/-!
# The sets of Section 4: `S_k(a)`, the constructed optimal ranking `a_opt`, and `R_k(i)`

Dütting, Li, Paes Leme, Spendlove and Teng, *Autobidding Equilibria in Sponsored Shopping*,
arXiv:2602.21966v2, Section 4 (p. 13: `S_k(a)`; p. 15: `a_opt`; pp. 16 and 18: `M_k`, `O_k`;
pp. 17–18: `S_k(a_{−i})`, `R_k(i)`).

**Formalization Note.**
* `topSet a k = S_k(a)`, the items in the first `k` ranks of `a` (all items when `k ≥ nm`).
* `optAlloc v a = a_opt` (p. 15): all items ranked by true value `v_ij`, non-increasing, ties
  broken in favour of the item that appears earlier in `a`. It is built with `Tuple.sort`, which
  sorts the ranks `t` of `a` by the key `(v(a t) reversed, t)` lexicographically.
* `M_k = topSet a k \ topSet (optAlloc v a) k` and `O_k = topSet (optAlloc v a) k \ topSet a k`
  are written out in the statements.
* `topSetWithout a i k = S_k(a_{−i})` (pp. 17–18), "the optimal set of top `k` items when `i` is
  excluded": the first `k` items of `a` after bidder `i`'s items are deleted (all of the other
  bidders' items if there are fewer than `k`). For `a` valid under bids `b ≥ 0` this is a top-`k`
  set of `b_{−i}`; when several top-`k` sets exist because of ties they all have the same bid sum,
  and this one is fixed (a declared reading).
* `replacementSet a i k = R_k(i) = S_k(a_{−i}) \ S_k(a)` (p. 18).
-/

open Finset

/-- `S_k(a)`: the items assigned to the first `k` ranks of `a` (p. 13). -/
def topSet {n m : ℕ} (a : Alloc n m) (k : ℕ) : Finset (Item n m) :=
  univ.filter fun x => ((a.symm x : Fin (n * m)) : ℕ) < k

/-- `a_opt` (p. 15): all items ranked by true value, non-increasing, ties broken in favour of
the item ranked earlier in `a`. -/
noncomputable def optAlloc {n m : ℕ} (v : Item n m → ℝ) (a : Alloc n m) : Alloc n m :=
  (Tuple.sort fun t => OrderDual.toDual (v (a t))).trans a

/-- `S_k(a_{−i})` (pp. 17–18): the first `k` items of `a` among the items not owned by
bidder `i`. -/
def topSetWithout {n m : ℕ} (a : Alloc n m) (i : Fin n) (k : ℕ) : Finset (Item n m) :=
  univ.filter fun x => x.1 ≠ i ∧
    (univ.filter fun t : Fin (n * m) => t < a.symm x ∧ (a t).1 ≠ i).card < k

/-- The replacement items `R_k(i) = S_k(a_{−i}) \ S_k(a)` (p. 18). -/
def replacementSet {n m : ℕ} (a : Alloc n m) (i : Fin n) (k : ℕ) : Finset (Item n m) :=
  topSetWithout a i k \ topSet a k

end AutobidShopping


