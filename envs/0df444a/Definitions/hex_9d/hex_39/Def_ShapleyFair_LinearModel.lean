-- Prove2me | Definitions.hex_9d.hex_39.Def_ShapleyFair_LinearModel
-- name    : ShapleyFair_LinearModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:06.246688+00:00
-- url     : https://prove2.me/theorems/9d39820d-4c9e-5528-b8c2-1a1c44c57417
-- title:
--   Linear valuations, per-item Shapley values, ranks, types, and hard families
-- statement:
--   Linear values are additive across items. The per-item cooperative game is the maximum-value game, explicitly zero on the empty coalition. Rank formulas use zero-based `Fin n` indices with denominator $t+1$, corresponding to the paper's 1-based rank $t$. The bundle defines type count, ratio bounds ignoring zero denominators, real harmonic sums, the exact $k$-type and $\gamma$ hard families, and capped-linear uniform-demand instances. It also defines the Section 4 algorithm's allocation (agent $i$ receives $\phi_i(e)/(v_i(e)\alpha_e)$ of item $e$, with $\alpha_e=\sum_{j:v_j(e)\ne0}\phi_j(e)/v_j(e)$; an item every agent values at zero goes to agent 0) and its unit-cost step count $m(n^2+8n+2)$.
-- source:
--   arXiv:2606.16743v1, Sections 4.1-4.3 and Appendix B, pp. 15-20, 24-26

import Definitions.hex_a0.hex_d0.Def_ShapleyFair_Model

noncomputable section

open scoped BigOperators

namespace ShapleyFair

def linearInstance {n m : ℕ} (a : Fin n → Fin m → ℝ) : Instance n m where
  value i x := ∑ e, x e * a i e

/-- The one-item maximum game, with the empty coalition explicitly assigned value zero. -/
def itemCoalitionValue {n : ℕ} (a : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  if S = ∅ then 0 else sSup {w : ℝ | ∃ i ∈ S, w = a i}

def itemMarginal {n : ℕ} (a : Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (i : Fin n) : ℝ :=
  itemCoalitionValue a (insert i (predecessors π i)) -
    itemCoalitionValue a (predecessors π i)

def itemShapley {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ π : Equiv.Perm (Fin n), itemMarginal a π i) /
    (Fintype.card (Equiv.Perm (Fin n)) : ℝ)

/-- The dummy value `v_{n+1}=0`, using zero-based `Fin n` ranks. -/
def nextValue {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  if h : i.1 + 1 < n then a ⟨i.1 + 1, h⟩ else 0

/-- The 1-based closed form of Lemma 4.2; a `Fin n` rank `t` has denominator `t+1`. -/
def itemShapleyClosedForm {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ t, if i.1 ≤ t.1 then (a t - nextValue a t) / (t.1 + 1 : ℝ) else 0

def typeCount {n m : ℕ} (a : Fin n → Fin m → ℝ) : ℕ := by
  classical
  exact (Finset.univ.image a).card

/-- A supplied `γ` bounds every ratio whose denominator is nonzero, exactly as in Theorem 4.1. -/
def RatioBound {n m : ℕ} (a : Fin n → Fin m → ℝ) (γ : ℝ) : Prop :=
  1 ≤ γ ∧ ∀ e i j, a j e ≠ 0 → a i e ≤ γ * a j e

def harmonicReal (r : ℕ) : ℝ :=
  ∑ t ∈ Finset.range r, 1 / (t + 1 : ℝ)

/-- The exact `k`-type lower-bound values, using rank `j+1`. -/
def fewTypeHardValue (k : ℕ) {n : ℕ} (j : Fin n) : ℝ :=
  (2 : ℝ) ^ (k - (Nat.log2 (j.1 + 1) + 1))

def fewTypeHardInstance (k n : ℕ) : Instance n 1 :=
  linearInstance fun j _ => fewTypeHardValue k j

def gammaHardValue (g : ℕ) {n : ℕ} (i : Fin n) : ℝ :=
  if i.1 + 1 ≤ g then (g : ℝ) / (i.1 + 1 : ℝ) else 1

def gammaHardInstance (g n : ℕ) : Instance n 1 :=
  linearInstance fun i _ => gammaHardValue g i

def singleCappedLinearInstance {n : ℕ} (a : Fin n → ℝ) (d : ℝ) : Instance n 1 where
  value i x := a i * min (x 0) d

def cappedShapleyClosedForm {n : ℕ} (a : Fin n → ℝ) (d : ℝ)
    (i : Fin n) : ℝ :=
  ∑ t, if i.1 ≤ t.1 then
    (a t - nextValue a t) / max (t.1 + 1 : ℝ) (1 / d) else 0

/-! ### The Section 4 allocation algorithm and its unit-cost running time -/

/-- `Σ_{i : v_i(e) ≠ 0} ϕ_i(e) / v_i(e)` on item `e`; agents with zero value are ignored
(footnote 5, p. 18). This is the per-item `α` of the proof of Theorem 4.6 (p. 19). -/
def itemRatio {n m : ℕ} (a : Fin n → Fin m → ℝ) (e : Fin m) : ℝ :=
  ∑ i, if a i e = 0 then 0 else itemShapley (fun j => a j e) i / a i e

/-- The allocation of the Theorem 4.6 algorithm (p. 19), item by item (Observation 4.4): agent `i`
receives `ϕ_i(e) / (v_i(e) · α_e)` of item `e`, with `α_e = itemRatio a e`. An item that every
agent values at zero (so `α_e = 0`) goes entirely to agent `0`. -/
def linearAlgAllocation {n m : ℕ} (a : Fin n → Fin m → ℝ) : Allocation n m := fun i e =>
  if itemRatio a e = 0 then (if i.1 = 0 then 1 else 0)
  else if a i e = 0 then 0 else itemShapley (fun j => a j e) i / (a i e * itemRatio a e)

/-- Unit-cost steps of that algorithm (one real arithmetic operation or comparison per step):
per item, `n * n` comparisons to sort the values, `3n` steps for the Corollary 4.3 recursion
(`O(n)` per item, p. 16), `2n` steps for `α_e`, `3n + 2` steps for the bundles. -/
def linearAlgCost (n m : ℕ) : ℕ :=
  m * (n * n + 8 * n + 2)

end ShapleyFair


