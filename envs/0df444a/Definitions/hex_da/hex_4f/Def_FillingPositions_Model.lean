-- Prove2me | Definitions.hex_da.hex_4f.Def_FillingPositions_Model
-- name    : FillingPositions_Model
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:09.973329+00:00
-- url     : https://prove2.me/theorems/da4fc56e-f421-5dbe-bea7-9382efaa140a
-- title:
--   Direct mechanisms, feasibility, accepted masses, optimality and common lotteries
-- statement:
--   There are $N\ge2$ grid points; types (outside options) and position qualities both lie on $\Theta=X=\{0,\tfrac1{N-1},\dots,1\}$, $x_k=\theta_k=k/(N-1)$. The type distribution $f$ is a full-support pmf with CDF $F(\theta_k)=\sum_{i\le k}f(\theta_i)$; the capacity $g$ is a pmf on $X$ (zeros allowed); $D>0$ is the mass of agents.
--
--   1. A **direct mechanism** gives each type $\theta_i$ a lottery $a(\cdot;\theta_i)\in\Delta(X\cup\{\emptyset\})$: $a(x_k;\theta_i)\ge0$, $\sum_k a(x_k;\theta_i)\le1$.
--   2. It is **feasible** if (IC$_{i,j}$) $\sum_{k\ge i}(x_k-\theta_i)a(x_k;\theta_i)\ge\sum_{k\ge i}(x_k-\theta_i)a(x_k;\theta_j)$ for all $i,j$; (Position-Feasibility) $D\sum_i a(x_k;\theta_i)f(\theta_i)\le g(x_k)$; (Agent-Feasibility) $\sum_k a(x_k;\theta_i)\le1$; (Ex-Post IR) $a(x_k;\theta_i)=0$ for $k<i$.
--   3. The **accepted mass** of $x_k$ is $s_k(a)=D\sum_{i=0}^k a(x_k;\theta_i)f(\theta_i)$.
--   4. $a$ is **optimal** for $V:\mathbb R^N_+\to\mathbb R$ if it is feasible and $V(s(a))\ge V(s(a'))$ for every feasible $a'$.
--   5. $a$ is a **common lottery** (Definition 1) if for some $\tilde a\in\Delta(X\cup\{\emptyset\})$, $a(x_k;\theta_i)=\tilde a(x_k)$ for $\theta_i\le x_k$ and $0$ otherwise.
--   6. $V_{\text{fill}}(s)=\sum_k s_k$.
--   7. Without capacities ($g(x_k)=\infty$, Corollary 3) feasibility and optimality omit Position-Feasibility.
--
--   **Formalization Note** A mechanism is a function $a\,i\,k=a(x_k;\theta_i)$ on $\mathrm{Fin}\,N\times\mathrm{Fin}\,N$. Both sides of IC sum over $k\ge i$: the misreporting type still rejects offers below its own outside option (double deviation). Footnote 10 (p. 4) says agents reject positions "strictly worse"; the acceptance rule $x\ge\theta$ and the formulas for $s_k$ and $F$ (inclusive) are followed. The CDF takes a natural-number index so that $F(\theta_{i\pm1})$ can be written; it is only used at indices $\le N-1$.
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Section 2, pp. 6–9 (model, direct mechanisms, Definition 1); Corollary 3, p. 48

import Mathlib

namespace FillingPositions

/-!
# The baseline model: direct mechanisms, feasibility, optimality and common lotteries

Honarvar, Krysta and Tang, *Filling Positions Without Transfers*, arXiv:2602.10428v1,
Section 2.1 (pp. 6–7), Section 2.2 (pp. 7–8), Definition 1 (p. 9), Corollary 3 (p. 48).

There are `N ≥ 2` grid points; types (outside options) and position qualities both lie on
`Θ = X = {0, 1/(N−1), …, 1}`, `x_k = k/(N−1)`, `θ_i = i/(N−1)`. The type distribution `f` is a
full-support pmf on `Θ` with CDF `F(θ_k) = Σ_{i ≤ k} f(θ_i)`; the capacity `g(x_k) ≥ 0` is a pmf
on `X` (zeros allowed, fn 14); `D > 0` is the mass of agents.

A direct mechanism `a : Θ → Δ(X ∪ {∅})` gives each type `θ_i` the probability `a(x_k; θ_i)` of
being offered `x_k`. It is *feasible* if
* (IC_{i,j}) for all `i, j`:
  `Σ_{k ≥ i} (x_k − θ_i) a(x_k; θ_i) ≥ Σ_{k ≥ i} (x_k − θ_i) a(x_k; θ_j)`,
* (Position-Feasibility) `D Σ_i a(x_k; θ_i) f(θ_i) ≤ g(x_k)` for all `k`,
* (Agent-Feasibility) `Σ_k a(x_k; θ_i) ≤ 1` for all `i`,
* (Ex-Post IR) `a(x_k; θ_i) = 0` for `k < i`.
The accepted mass of `x_k` is `s_k(a) = D Σ_{i=0}^{k} a(x_k; θ_i) f(θ_i)`. A mechanism is
*optimal* for `V` if it is feasible and `V(s(a)) ≥ V(s(a'))` for every feasible `a'`.
A mechanism is a *common lottery* (Definition 1) if there is `ã ∈ Δ(X ∪ {∅})` with
`a(x_k; θ_i) = ã(x_k)` for `θ_i ≤ x_k` and `0` otherwise.

**Formalization Note.**
* Grid indices are `Fin N`; `gridPt N k = k/(N−1)` is `x_k = θ_k`. Every theorem assumes
  `2 ≤ N`. A mechanism is `a : Fin N → Fin N → ℝ` with **`a i k = a(x_k; θ_i)`** (first argument
  the type, second the position).
* `Δ(X ∪ {∅})` is a sub-probability vector on positions (nonnegative, total `≤ 1`; the rest is
  `∅`). Nonnegativity is part of `IsFeasible`; the total is Agent-Feasibility.
* IC sums over `k ≥ i` on both sides: the misreporting type still rejects offers below its own
  outside option (double deviation, p. 9).
* `cdf f m = Σ_{i ≤ m} f i` takes a natural-number index so that `F(θ_{i−1})` and `F(θ_{i+1})`
  can be written; it is only evaluated at indices `≤ N − 1`, where it is the paper's `F`.
* Footnote 10 (p. 4) says an agent rejects positions "strictly worse"; the acceptance rule
  `x ≥ θ` (p. 7) and the formulas for `s_k` (sum over `i ≤ k`) and `F` (inclusive) are followed.
* `V : (Fin N → ℝ) → ℝ` is the designer objective on `ℝ^N_+`; its values off the orthant are
  never used (accepted masses are nonnegative).
* `IsFeasibleUncapped` / `IsOptimalUncapped` drop Position-Feasibility: they are the model of
  Corollary 3, where `g(x_k) = ∞` for every `k`.
-/

open Finset

/-- The grid point `k/(N−1)`: position quality `x_k` and outside option `θ_k` (p. 7). -/
noncomputable def gridPt (N : ℕ) (k : Fin N) : ℝ := (k : ℝ) / ((N : ℝ) - 1)

/-- `f` is a full-support probability mass function on the grid (p. 6). -/
def IsFullSupportPMF {N : ℕ} (f : Fin N → ℝ) : Prop :=
  (∀ i, 0 < f i) ∧ ∑ i, f i = 1

/-- `g` is a probability mass function on the grid, zeros allowed (p. 6, fn 14). -/
def IsPMF {N : ℕ} (g : Fin N → ℝ) : Prop :=
  (∀ k, 0 ≤ g k) ∧ ∑ k, g k = 1

/-- The CDF `F(θ_m) = Σ_{i ≤ m} f(θ_i)` (p. 6), indexed by a natural number `m ≤ N − 1`. -/
noncomputable def cdf {N : ℕ} (f : Fin N → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin N => (i : ℕ) ≤ m), f i

/-- A direct mechanism: `a i k` is the probability `a(x_k; θ_i)` that type `θ_i` is offered
position `x_k` (p. 7). -/
abbrev Mechanism (N : ℕ) := Fin N → Fin N → ℝ

/-- (IC_{i,j}) (p. 8): type `θ_i` does not gain by reporting `θ_j` and then accepting only the
offers `x_k ≥ θ_i`. -/
def IsIC {N : ℕ} (a : Mechanism N) (i j : Fin N) : Prop :=
  ∑ k ∈ Ici i, (gridPt N k - gridPt N i) * a j k ≤
    ∑ k ∈ Ici i, (gridPt N k - gridPt N i) * a i k

/-- (Ex-Post IR) (p. 8): `a(x_k; θ_i) = 0` for `k < i`. -/
def IsExPostIR {N : ℕ} (a : Mechanism N) : Prop :=
  ∀ i k : Fin N, k < i → a i k = 0

/-- Feasibility without the position-capacity constraint: lotteries in `Δ(X ∪ {∅})`
(nonnegative, Agent-Feasibility), all IC constraints and Ex-Post IR. This is the feasibility
notion of the model with `g(x_k) = ∞` (Corollary 3, p. 48). -/
def IsFeasibleUncapped {N : ℕ} (a : Mechanism N) : Prop :=
  (∀ i k, 0 ≤ a i k) ∧ (∀ i j, IsIC a i j) ∧ (∀ i, ∑ k, a i k ≤ 1) ∧ IsExPostIR a

/-- A feasible direct mechanism (p. 8): IC, Position-Feasibility, Agent-Feasibility, Ex-Post IR
(and lotteries in `Δ(X ∪ {∅})`). -/
def IsFeasible {N : ℕ} (f g : Fin N → ℝ) (D : ℝ) (a : Mechanism N) : Prop :=
  IsFeasibleUncapped a ∧ ∀ k, D * ∑ i, a i k * f i ≤ g k

/-- The accepted mass `s_k(a) = D Σ_{i=0}^{k} a(x_k; θ_i) f(θ_i)` (p. 8). -/
noncomputable def acceptedMass {N : ℕ} (f : Fin N → ℝ) (D : ℝ) (a : Mechanism N) :
    Fin N → ℝ :=
  fun k => D * ∑ i ∈ Iic k, a i k * f i

/-- The nonnegative orthant `ℝ^N_+`, the domain of the designer objective (p. 7). -/
def nonnegOrthant (N : ℕ) : Set (Fin N → ℝ) := {s | ∀ k, 0 ≤ s k}

/-- `a` is optimal for the objective `V` (given `f`, `g`, `D`) (p. 8): it is feasible and
attains the maximum of `V(s(·))` over feasible mechanisms. -/
def IsOptimal {N : ℕ} (V : (Fin N → ℝ) → ℝ) (f g : Fin N → ℝ) (D : ℝ) (a : Mechanism N) :
    Prop :=
  IsFeasible f g D a ∧
    ∀ a' : Mechanism N, IsFeasible f g D a' → V (acceptedMass f D a') ≤ V (acceptedMass f D a)

/-- Optimality in the model without capacity constraints (`g ≡ ∞`, Corollary 3, p. 48). -/
def IsOptimalUncapped {N : ℕ} (V : (Fin N → ℝ) → ℝ) (f : Fin N → ℝ) (D : ℝ)
    (a : Mechanism N) : Prop :=
  IsFeasibleUncapped a ∧
    ∀ a' : Mechanism N, IsFeasibleUncapped a' →
      V (acceptedMass f D a') ≤ V (acceptedMass f D a)

/-- The utilization objective `V_fill(s) = Σ_k s_k` (p. 7). -/
def Vfill {N : ℕ} (s : Fin N → ℝ) : ℝ := ∑ k, s k

/-- A lottery `ã ∈ Δ(X ∪ {∅})`: nonnegative probabilities on positions with total at most `1`. -/
def IsSubProb {N : ℕ} (c : Fin N → ℝ) : Prop :=
  (∀ k, 0 ≤ c k) ∧ ∑ k, c k ≤ 1

/-- The direct mechanism of the common lottery `c` (Definition 1, p. 9): type `θ_i` is offered
`x_k` with probability `c(x_k)` if `θ_i ≤ x_k`, and `0` otherwise. -/
def commonLotteryOf {N : ℕ} (c : Fin N → ℝ) : Mechanism N :=
  fun i k => if i ≤ k then c k else 0

/-- Definition 1 (p. 9): `a` is a common lottery if `a = commonLotteryOf ã` for some
`ã ∈ Δ(X ∪ {∅})`. -/
def IsCommonLottery {N : ℕ} (a : Mechanism N) : Prop :=
  ∃ c : Fin N → ℝ, IsSubProb c ∧ a = commonLotteryOf c

end FillingPositions


