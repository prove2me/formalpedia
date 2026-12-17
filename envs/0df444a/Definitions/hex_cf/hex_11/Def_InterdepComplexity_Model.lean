-- Prove2me | Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
-- name    : InterdepComplexity_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:03:34.638027+00:00
-- url     : https://prove2.me/theorems/cf1174c7-109b-5b6e-9f23-37914f4ac2e5
-- title:
--   Signals, allocation rules, performance ratios, signal orderings and the truthful polytope
-- statement:
--   Agents are $i\in\mathrm{Fin}\,n$ and signals $s_i\in\mathrm{Fin}\,k$ (0-based); a profile $s\in[k]^n$ is a function $\mathrm{Fin}\,n\to\mathrm{Fin}\,k$, $s_{-i}$ is a function on the other agents and $(t,s_{-i})$ is `join i t s_{-i}`.
--
--   1. **Allocation rule** (p. 4): $x_i(s)\in[0,1]$ with $\sum_i x_i(s)=1$ for every $s$ (eq. (1)); **deterministic** if every $x_i(s)\in\{0,1\}$.
--   2. **Signal orderings** $\sigma$: a binary relation $\sigma_i(s_{-i})$ on $[k]$ for every $i$ and $s_{-i}$. Induced by values (eq. (σ)): $(s_i,s_i')\in\sigma_i(s_{-i})$ iff $v_i(s_i,s_{-i})<v_i(s_i',s_{-i})$; by costs: iff $c_i(s_i,s_{-i})>c_i(s_i',s_{-i})$.
--   3. **Performance ratios** (eq. (ρ)): $\rho_i(s)=v_i(s)/\max_j v_j(s)$ for values, $\rho_i(s)=\min_j c_j(s)/c_i(s)$ for costs. A **ratio collection** has $\rho_i(s)\in(0,1]$ and some agent with $\rho_i(s)=1$ at every profile.
--   4. **Truthful polytope** (Definition 2.3): $T(\sigma)=\{x\mid x_i(s)\ge0,\ \sum_i x_i(s)=1,\ x_i(s_i,s_{-i})\le x_i(s_i',s_{-i})\ \forall (s_i,s_i')\in\sigma_i(s_{-i})\}$ and $TD(\sigma)=\{x\in T(\sigma)\mid x_i(s)\in\{0,1\}\}$.
--   5. **Integral vertices**: every extreme point of $T(\sigma)$ has integer coordinates.
--   6. `increasingOrders n k`: $\sigma_i(s_{-i})=\{(s_i,s_i')\mid s_i<s_i'\}$, the orderings of strictly increasing values.
--
--   **Formalization Note** The maximum/minimum over agents is `⨆`/`⨅` over `Fin n` (a maximum for $n\ge1$).
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Section 2 and Definition 2.3, pp. 4–6

import Mathlib

namespace InterdepComplexity

/-!
# Signals, allocation rules, performance ratios, signal orderings and the truthful polytope

Loiseau, Mauras and Xu, *Complexity of Auctions with Interdependence*, arXiv:2603.18668v1,
Section 2 (pp. 4–6, PDF 5–7): allocation rules and eq. (1) (p. 4), performance ratios (ρ)
(p. 4), signal orderings (σ) (p. 5), Definition 2.3 (truthful polytope `T(σ)` and `TD(σ)`, p. 6),
integral vertices and universal truthfulness (p. 6).

**Formalization Note.**
* Agents are `Fin n` and signals are `Fin k`, both **0-based**: the paper's agent `i ∈ [n]` is
  `i - 1 : Fin n` and its signal `s_i ∈ [k] = {1, …, k}` is `s_i - 1 : Fin k`. In particular the
  paper's agents 1 and 2 (Section 4.2.2) are `0` and `1 : Fin 2`. A signal profile `s ∈ [k]^n` is a
  function `Fin n → Fin k`.
* The profile of the other agents `s_{-i} ∈ [k]^{n-1}` is a function `{j // j ≠ i} → Fin k`
  (`Others n k i`), and `(s_i, s_{-i})` is `join i s_i s_{-i}`.
* A collection of signal orderings `σ = (σ_i(s_{-i}))` is any family of binary relations on
  `Fin k` indexed by `i` and `s_{-i}` (`SignalOrders n k`); `σ i r t t'` is `(t, t') ∈ σ_i(r)`.
  The orderings induced by value functions (`valueOrders`, eq. (σ)) and by cost functions
  (`costOrders`) are the paper's.
* An allocation rule is a real table `x : Fin n → Profile n k → ℝ`, `x i s = x_i(s)`.
* The performance ratios of value functions `v` are `ρ_i(s) = v_i(s) / max_j v_j(s)`
  (`valueRatios`) and of cost functions `c` are `ρ_i(s) = min_j c_j(s) / c_i(s)` (`costRatios`),
  eq. (ρ). The maximum and minimum over agents are `⨆ j` / `⨅ j` over the finite type `Fin n`;
  for `n ≥ 1` they are the maximum and minimum (for `n = 0` there is no agent to evaluate them at).
* "`T(σ)` has integral vertices" (`HasIntegralVertices`) means every extreme point of `T(σ)`
  (Mathlib's `Set.extremePoints ℝ`) has integer coordinates.
-/

/-- A signal profile `s = (s_i)_{i ∈ [n]} ∈ [k]^n` (0-based agents and signals). -/
abbrev Profile (n k : ℕ) := Fin n → Fin k

/-- The signals `s_{-i} ∈ [k]^{n-1}` of the agents other than `i`. -/
abbrev Others (n k : ℕ) (i : Fin n) := {j : Fin n // j ≠ i} → Fin k

/-- The profile `(t, s_{-i})`: agent `i` has signal `t`, every other agent `j` has `r j`. -/
def join {n k : ℕ} (i : Fin n) (t : Fin k) (r : Others n k i) : Profile n k :=
  fun j => if h : j = i then t else r ⟨j, h⟩

/-- The signals `s_{-i}` of the agents other than `i` in the profile `s`. -/
def others {n k : ℕ} (s : Profile n k) (i : Fin n) : Others n k i :=
  fun j => s j.1

/-- A collection of signal orderings `σ = (σ_i(s_{-i}))_{i, s_{-i}}`: for every agent `i` and
every `s_{-i}`, a binary relation on `[k]`; `σ i r t t'` means `(t, t') ∈ σ_i(r)`. -/
abbrev SignalOrders (n k : ℕ) := (i : Fin n) → Others n k i → Fin k → Fin k → Prop

/-- A (randomized) allocation rule as a real table: `x i s = x_i(s)`. -/
abbrev AllocRule (n k : ℕ) := Fin n → Profile n k → ℝ

/-- `x` is an allocation rule (p. 4): `x_i(s) ∈ [0,1]` and eq. (1), `∑_i x_i(s) = 1` for all `s`. -/
def IsAllocRule {n k : ℕ} (x : AllocRule n k) : Prop :=
  (∀ i s, 0 ≤ x i s ∧ x i s ≤ 1) ∧ ∀ s, ∑ i, x i s = 1

/-- `x` is deterministic (p. 4): every `x_i(s) ∈ {0, 1}`. -/
def IsDeterministic {n k : ℕ} (x : AllocRule n k) : Prop :=
  ∀ i s, x i s = 0 ∨ x i s = 1

/-- The monotonicity property (2) of Lemma 2.2 with respect to `σ`:
`x_i(s_i, s_{-i}) ≤ x_i(s'_i, s_{-i})` for all `i`, `s_{-i}` and `(s_i, s'_i) ∈ σ_i(s_{-i})`. -/
def IsMonotoneFor {n k : ℕ} (σ : SignalOrders n k) (x : AllocRule n k) : Prop :=
  ∀ (i : Fin n) (r : Others n k i) (t t' : Fin k), σ i r t t' → x i (join i t r) ≤ x i (join i t' r)

/-- Definition 2.3 (p. 6): the truthful polytope `T(σ)`, the set of tables `x` with
`x_i(s) ≥ 0`, `∑_i x_i(s) = 1` for every `s`, and the monotonicity constraints of `σ`. -/
def truthfulPolytope {n k : ℕ} (σ : SignalOrders n k) : Set (AllocRule n k) :=
  {x | (∀ i s, 0 ≤ x i s) ∧ (∀ s, ∑ i, x i s = 1) ∧ IsMonotoneFor σ x}

/-- Definition 2.3 (p. 6): `TD(σ) = {x ∈ T(σ) | x_i(s) ∈ {0,1} for all i, s}`. -/
def detTruthful {n k : ℕ} (σ : SignalOrders n k) : Set (AllocRule n k) :=
  {x | x ∈ truthfulPolytope σ ∧ IsDeterministic x}

/-- A set of tables has integral vertices: every extreme point has integer coordinates. -/
def HasIntegralVertices {n k : ℕ} (S : Set (AllocRule n k)) : Prop :=
  ∀ x ∈ Set.extremePoints ℝ S, ∀ i s, ∃ z : ℤ, x i s = z

/-- Eq. (ρ), value setting: `ρ_i(s) = v_i(s) / max_{j ∈ [n]} v_j(s)`. -/
noncomputable def valueRatios {n k : ℕ} (v : Fin n → Profile n k → ℝ) : Fin n → Profile n k → ℝ :=
  fun i s => v i s / ⨆ j, v j s

/-- Eq. (ρ), cost setting: `ρ_i(s) = min_{j ∈ [n]} c_j(s) / c_i(s)`. -/
noncomputable def costRatios {n k : ℕ} (c : Fin n → Profile n k → ℝ) : Fin n → Profile n k → ℝ :=
  fun i s => (⨅ j, c j s) / c i s

/-- Eq. (σ), value setting: `σ_i(s_{-i}) = {(s_i, s'_i) | v_i(s_i, s_{-i}) < v_i(s'_i, s_{-i})}`. -/
def valueOrders {n k : ℕ} (v : Fin n → Profile n k → ℝ) : SignalOrders n k :=
  fun i r t t' => v i (join i t r) < v i (join i t' r)

/-- Eq. (σ), cost setting: `σ_i(s_{-i}) = {(s_i, s'_i) | c_i(s_i, s_{-i}) > c_i(s'_i, s_{-i})}`. -/
def costOrders {n k : ℕ} (c : Fin n → Profile n k → ℝ) : SignalOrders n k :=
  fun i r t t' => c i (join i t' r) < c i (join i t r)

/-- A collection of performance ratios (Lemma 2.1, p. 4): every `ρ_i(s) ∈ (0, 1]`, and for every
profile `s` some agent `i` has `ρ_i(s) = 1`. -/
def IsRatioCollection {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) : Prop :=
  (∀ i s, 0 < ρ i s ∧ ρ i s ≤ 1) ∧ ∀ s, ∃ i, ρ i s = 1

/-- The signal orderings of strictly increasing value functions (proofs of Proposition 4.8 and
Theorems 4, 5): `σ_i(s_{-i}) = {(s_i, s'_i) | s_i < s'_i}`. -/
def increasingOrders (n k : ℕ) : SignalOrders n k :=
  fun _ _ t t' => t < t'

end InterdepComplexity


