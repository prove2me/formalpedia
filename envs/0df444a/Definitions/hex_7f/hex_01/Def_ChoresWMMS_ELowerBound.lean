-- Prove2me | Definitions.hex_7f.hex_01.Def_ChoresWMMS_ELowerBound
-- name    : ChoresWMMS_ELowerBound
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T22:45:02.714132+00:00
-- url     : https://prove2.me/theorems/7f01a7d0-84ce-5c0f-8d56-3c4a782ff9b0
-- title:
--   The Nguyen–Elbassioni–Rothe lower-bound family $I_{t,K}$
-- statement:
--   This is the lower-bound family $I_{t,K}$ of Nguyen, Elbassioni and Rothe. For suitable parameters, no allocation is better than (almost) $e$-WMMS, which strengthens the factor-$2$ lower bound of Theorem 4 of the mission paper.
--
--   Fix integers $t\ge4$ and $K\ge1$, and put $g=1+\frac1t$ and $q=g^{t-3}$. Indexing from $0$:
--
--   1. There are $K$ groups $G_0,\dots,G_{K-1}$ of agents and $K$ blocks $M_0,\dots,M_{K-1}$ of items. Group $G_a$ and block $M_a$ each have $n_a=2^a$ members, so there are $2^K-1$ agents and $2^K-1$ items.
--   2. **Weights.** The single root agent of $G_0$ has weight $w_0=t$. Every agent of $G_a$ with $a\ge1$ has weight
--   $$
--   w_a=\frac{g^{a-1}}{2^a},
--   $$
--   so the total weight of group $a\ge1$ is $W_a=g^{a-1}$, and the total weight of groups $0,\dots,\ell$ is $t\,g^{\ell}$.
--   3. **Costs.** An agent of group $a$ values every item of block $b$ at
--   $$
--   v_a(h)=\frac1{2^{\max(a,b)}}.
--   $$
--   All costs are strictly positive, and all agents agree on the order of the items (identical ordering).
--
--   **Formalization Note** Agents and items are both the type `Node K` $=\Sigma\,a<K,\ \mathrm{Fin}(2^a)$; the paper indexes groups from $1$.
-- source:
--   Nguyen, Elbassioni, Rothe, 'Improving the Bounds on Approximating Weighted Maximin Share for Chores', Section 5.1 (Agent groups, weights, and additive costs), eqs. (23)-(26), pp. 11-12.

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

/-!
# The lower-bound family `I_{t,K}` of Nguyen–Elbassioni–Rothe (WMMS factor → e)

Nguyen, Elbassioni, Rothe, *Improving the Bounds on Approximating Weighted Maximin Share for
Chores*, Section 5.1 (pp. 11–12), indexed from `0`:

* `K` groups `G_0, …, G_{K-1}` of agents and `K` blocks `M_0, …, M_{K-1}` of items; group and
  block `a` have `n_a = 2^a` members. Agents and items are both `Node K = Σ a : Fin K, Fin (2^a)`.
* `g = 1 + 1/t`, `q = g^(t-3)`.
* Weights: the root agent (group `0`) has weight `t`; an agent of group `a ≥ 1` has weight
  `g^(a-1) / 2^a`, so the group's total weight is `W_a = g^(a-1)` (paper eq. (24), 1-indexed).
* Costs: an agent of group `a` values an item of block `b` at `1 / 2^max(a,b)` (paper eq. (26)).
-/

noncomputable section

namespace ChoresWMMS.ELB

/-- Agents and items of `I_{t,K}`: a group/block index `a < K` and a position `< 2^a`. -/
abbrev Node (K : ℕ) := Σ a : Fin K, Fin (2 ^ (a : ℕ))

instance (K : ℕ) [NeZero K] : Nonempty (Node K) := ⟨⟨0, ⟨0, by positivity⟩⟩⟩

/-- `g = 1 + 1/t`. -/
def g (t : ℕ) : ℝ := 1 + 1 / (t : ℝ)

/-- `q = g^(t-3)`. -/
def q (t : ℕ) : ℝ := g t ^ (t - 3)

/-- Weight of an agent: `t` for the root, `g^(a-1) / 2^a` for an agent of group `a ≥ 1`. -/
def weight (t : ℕ) {K : ℕ} (x : Node K) : ℝ :=
  if (x.1 : ℕ) = 0 then (t : ℝ) else g t ^ ((x.1 : ℕ) - 1) / 2 ^ (x.1 : ℕ)

/-- Cost of item `h` (block `b`) for agent `x` (group `a`): `1 / 2^max(a,b)`. -/
def cost {K : ℕ} (x h : Node K) : ℝ := 1 / 2 ^ max (x.1 : ℕ) (h.1 : ℕ)

/-- The instance `I_{t,K}`. -/
def inst (t K : ℕ) : Instance (Node K) (Node K) := ⟨fun x => weight t x, fun x h => cost x h⟩

end ChoresWMMS.ELB


