-- Prove2me | Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound
-- name    : ChoresWMMS_LowerBound
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:53.27548+00:00
-- url     : https://prove2.me/theorems/2b5c93f5-2ffa-5e6e-80b8-ccb4ab5ac53b
-- title:
--   The hard instance of Theorem 4 and fractional allocations
-- statement:
--   For an integer $k$ and $\Delta=2^k$: groups $G_1,\dots,G_k$ with $n_i=\Delta^{i-1}$ agents, weights $w_1=1$, $w_i=2^{i-2}/n_i$; item blocks $M_1$ (one item) and, for $i\ge 2$, $M_i=M_i^1\cup M_i^2$ with $|M_i^1|=n_i/2$, $|M_i^2|=n_i$; $T_i$ the first $m_i/3-(m_1+\dots+m_{i-1})$ items of $M_i^1$ ($m_1=1$, $m_i=\tfrac32\Delta^{i-1}$), $T'_i=M_i^1\setminus T_i$, $B_i=M_1\cup\dots\cup M_{i-1}\cup T_i$. An agent of $G_j$ pays $w_i$ on $M_i^1$ and $w_i/2$ on $M_i^2$ for $i>j$; an agent of $G_i$ ($i\ge2$) pays $2w_i$ on $B_i$, $0$ on $T'_i$ and $w_i$ on $M_i^2$ (corrected from the printed $2^{i-2}/(2n_i)$); the agent of $G_1$ pays $1$ on $M_1$. A fractional allocation has $0\le f(a,e)\le1$ and $\sum_a f(a,e)=1$; agent $a$ pays $\sum_e v_a(e)f(a,e)$; $\beta_i=\sum_{a\in G_i,e\in M^2_{i+1}}f(a,e)/|M^2_{i+1}|$.
-- source:
--   Bo Li, Fangxiao Wang and Shiji Xing, Constant Weighted Maximin Share Approximations for Chores, arXiv:2510.06581v2, Section 5.1, p. 16; Appendix C.1, pp. 32-33

import Definitions.hex_8c.hex_90.Def_ChoresWMMS_Model

/-!
# The hard instance of Theorem 4 and fractional allocations

arXiv:2510.06581v2, Section 5.1 (p. 16) and Appendix C.1 (pp. 32–33). Groups and item blocks are
indexed 1-based as in the paper; `Δ = 2^k`.

* Agents: group `G_i` (`1 ≤ i ≤ k`) has `n_i = Δ^{i−1}` agents; the agent `⟨g, j⟩` lies in group
  `g + 1`.
* Items: `M_1` is a single item (`Sum.inl ()`); for `2 ≤ i ≤ k`, `M_i = M_i^1 ∪ M_i^2` with
  `|M_i^1| = n_i/2` and `|M_i^2| = n_i`; the item `Sum.inr ⟨g, ·⟩` lies in block `g + 2`.
  `T_i` is the set of the first `|T_i| = m_i/3 − (m_1 + ⋯ + m_{i−1})` items of `M_i^1` and
  `T'_i = M_i^1 \ T_i`; the paper lets the partition `M_i^1 ∪ M_i^2` and `T_i` be arbitrary,
  and all choices give isomorphic instances.
* Weights: `w_1 = 1`, `w_i = 2^{i−2}/n_i` (`W_i = 2^{i−2}`), as printed (not normalized).
* Costs (p. 16, and Figure 2): an agent of `G_j` pays `w_i` on `M_i^1` and `w_i/2` on `M_i^2` for
  `i > j`; an agent of `G_i`, `i ≥ 2`, pays `2w_i` on `B_i = M_1 ∪ ⋯ ∪ M_{i−1} ∪ T_i`, `0` on
  `T'_i` and `w_i` on `M_i^2` (printed `2^{i−2}/(2n_i) = w_i`; the value `w_i` is the one
  Figure 2, Lemma 2 and Property 2 use); the agent of `G_1` pays `1` on `M_1`.
-/

noncomputable section

namespace ChoresWMMS

open Finset

/-- Agents of the Theorem 4 instance: `n_i = Δ^{i−1}` agents in group `i = g + 1`. -/
abbrev T4Agent (k : ℕ) : Type := Σ g : Fin k, Fin ((2 ^ k) ^ g.val)

/-- Items of the Theorem 4 instance: the item of `M_1`, then for every block `i = g + 2 ≤ k` the
`n_i / 2` items of `M_i^1` and the `n_i` items of `M_i^2`. -/
abbrev T4Item (k : ℕ) : Type :=
  Unit ⊕ Σ g : Fin (k - 1), (Fin ((2 ^ k) ^ (g.val + 1) / 2) ⊕ Fin ((2 ^ k) ^ (g.val + 1)))

instance (k : ℕ) [NeZero k] : Nonempty (T4Agent k) := ⟨⟨0, ⟨0, by simp⟩⟩⟩

namespace T4

/-- The (1-based) group of an agent. -/
def agentGroup {k : ℕ} (a : T4Agent k) : ℕ := a.1.val + 1

/-- The (1-based) block `i` with `e ∈ M_i`. -/
def itemGroup {k : ℕ} : T4Item k → ℕ
  | Sum.inl _ => 1
  | Sum.inr ⟨g, _⟩ => g.val + 2

/-- `w_i`: `w_1 = 1` and `w_i = 2^{i−2}/n_i` with `n_i = Δ^{i−1}`. -/
def weight (k i : ℕ) : ℝ :=
  if i = 1 then 1 else (2 : ℝ) ^ (i - 2) / ((2 : ℝ) ^ k) ^ (i - 1)

/-- `m_i = |M_i|`: `m_1 = 1`, `m_i = (3/2) Δ^{i−1}`. -/
def blockSize (k i : ℕ) : ℕ :=
  if i = 1 then 1 else 3 * (2 ^ k) ^ (i - 1) / 2

/-- `|T_i| = m_i/3 − (m_1 + ⋯ + m_{i−1})` for `i ≥ 2`. -/
def tSize (k i : ℕ) : ℕ :=
  (2 ^ k) ^ (i - 1) / 2 - ∑ j ∈ Ico 1 i, blockSize k j

/-- `e ∈ M_i^2`. -/
def isM2 {k : ℕ} (i : ℕ) : T4Item k → Bool
  | Sum.inr ⟨g, Sum.inr _⟩ => decide (g.val + 2 = i)
  | _ => false

/-- `e ∈ B_j = M_1 ∪ ⋯ ∪ M_{j−1} ∪ T_j` (`B_1 = ∅`). -/
def inB {k : ℕ} (j : ℕ) : T4Item k → Bool
  | Sum.inl _ => decide (1 < j)
  | Sum.inr ⟨g, Sum.inl p⟩ => decide (g.val + 2 < j) || (decide (g.val + 2 = j) && decide (p.val < tSize k j))
  | Sum.inr ⟨g, Sum.inr _⟩ => decide (g.val + 2 < j)

/-- The cost of item `x` for an agent of group `j`. -/
def cost (k : ℕ) (j : ℕ) : T4Item k → ℝ
  | Sum.inl _ => if j = 1 then 1 else 2 * weight k j
  | Sum.inr ⟨g, Sum.inl p⟩ =>
      if g.val + 2 < j then 2 * weight k j
      else if g.val + 2 = j then (if p.val < tSize k j then 2 * weight k j else 0)
      else weight k (g.val + 2)
  | Sum.inr ⟨g, Sum.inr _⟩ =>
      if g.val + 2 < j then 2 * weight k j
      else if g.val + 2 = j then weight k j
      else weight k (g.val + 2) / 2

end T4

/-- The instance `I` of Theorem 4 (p. 16) for the integer `k` (with `Δ = 2^k`), with the
printed weights. -/
def thm4Instance (k : ℕ) : Instance (T4Agent k) (T4Item k) where
  w a := T4.weight k (T4.agentGroup a)
  v a x := T4.cost k (T4.agentGroup a) x

/-- A fractional allocation (p. 32): `0 ≤ f(a, e) ≤ 1` and `∑_a f(a, e) = 1` for every item. -/
structure FractionalAllocation (N M : Type) [Fintype N] where
  f : N → M → ℝ
  nonneg : ∀ a e, 0 ≤ f a e
  le_one : ∀ a e, f a e ≤ 1
  sum_one : ∀ e, ∑ a, f a e = 1

/-- Agent `a`'s cost `∑_e v_a(e) f(a, e)` under a fractional allocation (p. 32). -/
def fracCost {N M : Type} [Fintype N] [Fintype M] (I : Instance N M)
    (X : FractionalAllocation N M) (a : N) : ℝ :=
  ∑ e, I.v a e * X.f a e

/-- `β_i = ∑_{a ∈ G_i, e ∈ M^2_{i+1}} f(a, e) / |M^2_{i+1}|` (p. 33), with
`|M^2_{i+1}| = n_{i+1} = Δ^i`. -/
def betaShare (k : ℕ) (X : FractionalAllocation (T4Agent k) (T4Item k)) (i : ℕ) : ℝ :=
  (∑ a ∈ univ.filter (fun a : T4Agent k => T4.agentGroup a = i),
      ∑ e ∈ univ.filter (fun e : T4Item k => T4.isM2 (i + 1) e = true), X.f a e) /
    ((2 : ℝ) ^ k) ^ i

end ChoresWMMS


