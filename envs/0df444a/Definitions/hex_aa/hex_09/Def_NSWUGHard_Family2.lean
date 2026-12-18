-- Prove2me | Definitions.hex_aa.hex_09.Def_NSWUGHard_Family2
-- name    : NSWUGHard_Family2
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:35.827845+00:00
-- url     : https://prove2.me/theorems/aa090d58-0831-5d77-b42a-318f173ed648
-- title:
--   Problem Instance Family 2 and the YES/NO sets of Theorem 4.1
-- statement:
--   An instance of Problem Instance Family 2 (parameter $\varepsilon\in\mathbb Q$) is an additive rational instance together with a partition of its $n\ge1$ agents into $k$ equally sized groups $N_1,\dots,N_k$ and a designation of large goods: group $N_j$ has $2|N_j|/3$ large goods, each valued $1/\varepsilon$ by the agents of $N_j$ and $0$ by all other agents; all values are nonnegative; and for the set $G'$ of goods that are not large, $v_u(G')\le1+\varepsilon$ for every agent $u$. The partition and the large goods are part of the encoded input.
--
--   YES set: Family 2 instances with an allocation $X$ in which $2n/3$ agents are allocated a large good they value at $1/\varepsilon$ and every other agent has utility at least $(3/n)(1-\varepsilon)$. NO set: Family 2 instances such that for every allocation in which $2n/3$ agents receive a large good they value at $1/\varepsilon$, the set $N'$ of the other agents has $\sum_{u\in N'}v_u(X_u)\le65/81+3\varepsilon$.
-- source:
--   Vignesh Viswanathan, Improved Hardness Results for Nash Social Welfare, Budgeted Allocation and GAP via the Unique Games Conjecture, arXiv:2605.27098v2, Problem Instance Family 2 and Theorem 4.1, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_26.hex_4a.Def_NSWUGHard_Approx

noncomputable section
open Classical

namespace NSWUGHard

/-- Data of a **Problem Instance Family 2** instance (arXiv:2605.27098v2, p. 13): an additive
rational instance, a number `k` of groups, the group `group u` of every agent, and for every good
either the group whose large good it is (`large g = some j`) or `none` for the other goods `G'`.
The partition and the designation of the large goods are part of the input. -/
structure Family2Instance where
  inst : AddInstance
  k : ℕ
  group : Fin inst.n → Fin k
  large : Fin inst.m → Option (Fin k)

namespace Family2Instance

/-- **Problem Instance Family 2**, parameterized by `ε` (p. 13): `n ≥ 1` agents, nonnegative
values; the `k` groups `N_1, …, N_k` have equal size; group `j` has `2|N_j|/3` large goods, each
valued at `1/ε` by the agents of `N_j` and `0` by all other agents; and for the set `G'` of the
goods that are not large, `v_u(G') ≤ 1 + ε` for every agent `u`. -/
def IsFamily2 (ε : ℚ) (I : Family2Instance) : Prop :=
  0 < I.inst.n ∧ I.inst.Nonneg ∧
  (∀ j j' : Fin I.k, (Finset.univ.filter (fun u => I.group u = j)).card =
      (Finset.univ.filter (fun u => I.group u = j')).card) ∧
  (∀ j : Fin I.k, 3 * (Finset.univ.filter (fun g => I.large g = some j)).card =
      2 * (Finset.univ.filter (fun u => I.group u = j)).card) ∧
  (∀ g j u, I.large g = some j → I.inst.val u g = if I.group u = j then 1 / ε else 0) ∧
  (∀ u, ∑ g ∈ Finset.univ.filter (fun g => I.large g = none), I.inst.val u g ≤ 1 + ε)

/-- Binary encoding: the additive instance, `k`, the group of every agent, and for every good
`false` (not large) or `true` followed by its group. -/
def enc (I : Family2Instance) : List Bool :=
  I.inst.enc ++ encNat I.k ++
    (List.finRange I.inst.n).flatMap (fun u => encNat ((I.group u : Fin I.k) : ℕ)) ++
    (List.finRange I.inst.m).flatMap (fun g =>
      match I.large g with
      | none => [false]
      | some j => true :: encNat (j : ℕ))

/-- The agents who are allocated, in `X`, a large good they value at `1/ε`. -/
def valuedLargeRecipients (ε : ℚ) (I : Family2Instance)
    (X : Allocation (Fin I.inst.n) (Fin I.inst.m)) : Finset (Fin I.inst.n) :=
  Finset.univ.filter (fun u => ∃ g, X g = some u ∧ (I.large g).isSome ∧ I.inst.val u g = 1 / ε)

end Family2Instance

open Family2Instance

/-- YES case of Theorem 4.1 (p. 13): a Family 2 instance with an allocation `X` in which `2n/3`
agents are allocated a large good they value at `1/ε` and every other agent has utility at least
`(3/n)(1 − ε)`. -/
def fam2Yes (ε : ℚ) : Set (List Bool) :=
  {w | ∃ I : Family2Instance, IsFamily2 ε I ∧ w = I.enc ∧
    ∃ X : Allocation (Fin I.inst.n) (Fin I.inst.m),
      3 * (valuedLargeRecipients ε I X).card = 2 * I.inst.n ∧
      ∀ u, u ∉ valuedLargeRecipients ε I X →
        (3 / (I.inst.n : ℝ)) * (1 - (ε : ℝ)) ≤ bundleValue I.inst.realVal X u}

/-- NO case of Theorem 4.1 (p. 13): a Family 2 instance in which, for every allocation `X` where
`2n/3` agents receive a large good they value at `1/ε`, the agents `N'` who do not receive one
have total utility `Σ_{u∈N'} v_u(X_u) ≤ 65/81 + 3ε`. -/
def fam2No (ε : ℚ) : Set (List Bool) :=
  {w | ∃ I : Family2Instance, IsFamily2 ε I ∧ w = I.enc ∧
    ∀ X : Allocation (Fin I.inst.n) (Fin I.inst.m),
      3 * (valuedLargeRecipients ε I X).card = 2 * I.inst.n →
      ∑ u ∈ Finset.univ.filter (fun u => u ∉ valuedLargeRecipients ε I X),
          bundleValue I.inst.realVal X u ≤ 65 / 81 + 3 * (ε : ℝ)}

end NSWUGHard


