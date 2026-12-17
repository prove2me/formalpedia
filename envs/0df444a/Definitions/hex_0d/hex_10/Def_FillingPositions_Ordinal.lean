-- Prove2me | Definitions.hex_0d.hex_10.Def_FillingPositions_Ordinal
-- name    : FillingPositions_Ordinal
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:25:30.348888+00:00
-- url     : https://prove2.me/theorems/0d102f41-2719-56d4-a519-55a4a4d40246
-- title:
--   The model with common ordinal preferences (Section 5, Appendix D.2)
-- statement:
--   Qualities $q_0<\dots<q_{N-1}$; a type is $(v,\gamma)$ with $v\in Q$ the outside option and $\gamma$ in a finite set $\Gamma$; $u(\cdot;\gamma)$ is strictly increasing. $h$ is the joint pmf of $(v,\gamma)$, $h_Q$, $h_\Gamma$ its marginals, $H(q_m)=\sum_{i\le m}h_Q(q_i)$; **independence** means $h(q_i,\gamma)=h_Q(q_i)h_\Gamma(\gamma)$.
--
--   A direct mechanism $a(q_k;q_i,\gamma)$ is **feasible** if (IC) $\sum_{k\ge i}(u(q_k;\gamma)-u(q_i;\gamma))a(q_k;q_i,\gamma)\ge\sum_{k\ge i}(u(q_k;\gamma)-u(q_i;\gamma))a(q_k;q_j,\gamma')$ for all $i,j,\gamma,\gamma'$; (Position-Feasibility) $D\sum_i\sum_\gamma a(q_k;q_i,\gamma)h(q_i,\gamma)\le g(q_k)$; (Agent-Feasibility) $\sum_k a(q_k;q_i,\gamma)\le1$; (Ex-Post IR) $a(q_k;q_i,\gamma)=0$ for $k<i$; lotteries are nonnegative. Accepted masses $s_k=D\sum_\gamma\sum_{v\le q_k}h(v,\gamma)a(q_k;v,\gamma)$; optimality as in the baseline. A **common lottery** is $a(q_k;v_i,\gamma)=\tilde a(q_k)\mathbf 1[v_i\le q_k]$ with one $\tilde a\in\Delta(Q\cup\{\emptyset\})$ for all $\gamma$.
--
--   **Formalization Note** Only the utilities $u(q_k;\gamma)$ enter, so they are a function $u\,\gamma\,k$, strictly increasing in $k$. Appendix D.2's IC writes $a(x_k;q_j,\gamma')$ and its feasibility constraints range over $\{0,\dots,N\}$; these are index typos for $a(q_k;q_j,\gamma')$ and $\{0,\dots,N-1\}$.
-- source:
--   Honarvar, Krysta and Tang, Filling Positions Without Transfers, arXiv:2602.10428v1, Section 5, pp. 22–23; Appendix D.2, p. 52

import Mathlib
import Definitions.hex_da.hex_4f.Def_FillingPositions_Model

namespace FillingPositions

/-!
# The model with common ordinal preferences (Section 5, Appendix D.2)

Honarvar, Krysta and Tang, *Filling Positions Without Transfers*, arXiv:2602.10428v1,
Section 5 (pp. 22–23) and Appendix D.2 (p. 52).

Position qualities `Q = {q_0 < … < q_{N−1}}`; an agent's type is `(v, γ)` with `v ∈ Q` the quality
of his outside option and `γ ∈ Γ` (finite) his utility parameter; `u(·; γ)` is strictly
increasing. `h` is the joint pmf of `(v, γ)`, `h_Q` and `h_Γ` its marginals, `H` the CDF of `v`.
A direct mechanism is `a : Q × Γ → Δ(Q ∪ {∅})`; it is feasible if
* (IC) for all `i, j` and `γ, γ'`:
  `Σ_{k ≥ i} (u(q_k;γ) − u(q_i;γ)) a(q_k; q_i, γ) ≥ Σ_{k ≥ i} (u(q_k;γ) − u(q_i;γ)) a(q_k; q_j, γ')`,
* (Position-Feasibility) `D Σ_i Σ_γ a(q_k; q_i, γ) h(q_i, γ) ≤ g(q_k)`,
* (Agent-Feasibility) `Σ_k a(q_k; q_i, γ) ≤ 1`,
* (Ex-Post IR) `a(q_k; q_i, γ) = 0` for `k < i`.
Accepted masses: `s_k(a) = D Σ_γ Σ_{v ≤ q_k} h(v, γ) a(q_k; v, γ)`. A common lottery is
`a(q_k; v_i, γ) = ã(q_k) · 1[v_i ≤ q_k]` with `ã ∈ Δ(Q ∪ {∅})` independent of `γ` (p. 23).

**Formalization Note.**
* Qualities are indexed by `Fin N` (`q_0 < … < q_{N−1}`); only the utilities `u(q_k; γ)` enter
  the model, so `u γ k` stands for `u(q_k; γ)` and "`u(·; γ)` strictly increasing" is
  `StrictMono (u γ)` (a strictly increasing function on `Q` extends to one on `ℝ`).
* A mechanism is `b : Fin N → Γ → Fin N → ℝ` with **`b i γ k = a(q_k; q_i, γ)`**.
* Appendix D.2 writes `a(x_k; q_j, γ')` on the right-hand side of IC and lets `k`, `i` range over
  `{0, …, N}` in the feasibility constraints; these are index typos for `a(q_k; q_j, γ')` and
  `{0, …, N − 1}` (there are only `N` qualities).
* `outsideCdf h m = H(q_m) = Σ_{i ≤ m} h_Q(q_i)`, natural-number index as in `cdf`.
* Convexity of `1/H(u^{−1}(·; γ))` on `u(Q; γ)` is `ConvexOnGrid (u γ) (fun k => 1 / outsideCdf h k)`
  (the function takes the value `1/H(q_k)` at the point `u(q_k; γ)`).
-/

open Finset

/-- A mechanism of the enriched model: `b i γ k = a(q_k; q_i, γ)`. -/
abbrev OrdMechanism (N : ℕ) (Γ : Type*) := Fin N → Γ → Fin N → ℝ

/-- `h` is a joint pmf on `Q × Γ`. -/
def IsJointPMF {N : ℕ} {Γ : Type*} [Fintype Γ] (h : Fin N → Γ → ℝ) : Prop :=
  (∀ i γ, 0 ≤ h i γ) ∧ ∑ i, ∑ γ, h i γ = 1

/-- The marginal pmf `h_Q` of the outside-option quality. -/
def outsideMarginal {N : ℕ} {Γ : Type*} [Fintype Γ] (h : Fin N → Γ → ℝ) (i : Fin N) : ℝ :=
  ∑ γ, h i γ

/-- The marginal pmf `h_Γ` of the utility parameter. -/
def typeMarginal {N : ℕ} {Γ : Type*} (h : Fin N → Γ → ℝ) (γ : Γ) : ℝ :=
  ∑ i, h i γ

/-- The CDF `H(q_m) = Σ_{i ≤ m} h_Q(q_i)` of the outside-option quality. -/
noncomputable def outsideCdf {N : ℕ} {Γ : Type*} [Fintype Γ] (h : Fin N → Γ → ℝ) (m : ℕ) : ℝ :=
  ∑ i ∈ univ.filter (fun i : Fin N => (i : ℕ) ≤ m), outsideMarginal h i

/-- Independence of `v` and `γ` (Proposition 7, p. 23): `h(q_i, γ) = h_Q(q_i) h_Γ(γ)`. -/
def IsIndependent {N : ℕ} {Γ : Type*} [Fintype Γ] (h : Fin N → Γ → ℝ) : Prop :=
  ∀ i γ, h i γ = outsideMarginal h i * typeMarginal h γ

/-- IC for type `(q_i, γ)` not to report `(q_j, γ')` (p. 52). -/
def IsICOrd {N : ℕ} {Γ : Type*} (u : Γ → Fin N → ℝ) (b : OrdMechanism N Γ) (i : Fin N) (γ : Γ)
    (j : Fin N) (γ' : Γ) : Prop :=
  ∑ k ∈ Ici i, (u γ k - u γ i) * b j γ' k ≤ ∑ k ∈ Ici i, (u γ k - u γ i) * b i γ k

/-- A feasible direct mechanism of the enriched model (p. 52). -/
def IsFeasibleOrd {N : ℕ} {Γ : Type*} [Fintype Γ] (u : Γ → Fin N → ℝ) (h : Fin N → Γ → ℝ)
    (g : Fin N → ℝ) (D : ℝ) (b : OrdMechanism N Γ) : Prop :=
  (∀ i γ k, 0 ≤ b i γ k) ∧ (∀ i γ j γ', IsICOrd u b i γ j γ') ∧
    (∀ k, D * ∑ i, ∑ γ, b i γ k * h i γ ≤ g k) ∧ (∀ i γ, ∑ k, b i γ k ≤ 1) ∧
    (∀ i γ k, k < i → b i γ k = 0)

/-- Accepted masses `s_k(a) = D Σ_γ Σ_{v ≤ q_k} h(v, γ) a(q_k; v, γ)`. -/
noncomputable def acceptedMassOrd {N : ℕ} {Γ : Type*} [Fintype Γ] (h : Fin N → Γ → ℝ) (D : ℝ)
    (b : OrdMechanism N Γ) : Fin N → ℝ :=
  fun k => D * ∑ γ, ∑ i ∈ Iic k, h i γ * b i γ k

/-- Optimality for the objective `V` in the enriched model. -/
def IsOptimalOrd {N : ℕ} {Γ : Type*} [Fintype Γ] (V : (Fin N → ℝ) → ℝ) (u : Γ → Fin N → ℝ)
    (h : Fin N → Γ → ℝ) (g : Fin N → ℝ) (D : ℝ) (b : OrdMechanism N Γ) : Prop :=
  IsFeasibleOrd u h g D b ∧
    ∀ b' : OrdMechanism N Γ, IsFeasibleOrd u h g D b' →
      V (acceptedMassOrd h D b') ≤ V (acceptedMassOrd h D b)

/-- A common lottery of the enriched model (p. 23): `a(q_k; v_i, γ) = ã(q_k) · 1[v_i ≤ q_k]`
for one `ã ∈ Δ(Q ∪ {∅})` not depending on `γ`. -/
def IsCommonLotteryOrd {N : ℕ} {Γ : Type*} (b : OrdMechanism N Γ) : Prop :=
  ∃ c : Fin N → ℝ, IsSubProb c ∧ ∀ i γ k, b i γ k = if i ≤ k then c k else 0

end FillingPositions


