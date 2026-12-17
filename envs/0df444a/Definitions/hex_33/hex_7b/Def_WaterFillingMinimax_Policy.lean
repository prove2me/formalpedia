-- Prove2me | Definitions.hex_33.hex_7b.Def_WaterFillingMinimax_Policy
-- name    : WaterFillingMinimax_Policy
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:18:07.523556+00:00
-- url     : https://prove2.me/theorems/337bf97d-7d9d-53ae-a575-60186d68118e
-- title:
--   Non-anticipating (randomized) allocation policies, their loads $\ell_t$, $\mathcal A(E)$, $\mathbb E[\mathcal A(E)]$, and water-filling (Definition 4)
-- statement:
--   1. A **history** is the list of past requests and the allocations made on them. A deterministic **policy** maps the history and the current request $(N_t,q_t)$ to an allocation $x_t$. It never sees later requests (non-anticipating). It is feasible if $x_t\in\Delta(N_t,q_t)$ for every playable request ($N_t\ne\emptyset$, $q_t>0$).
--   2. Running a policy $\mathcal A$ on $E$ gives allocations $x_1,\dots,x_m$, intermediate loads $\ell_k=\sum_{s\le k}x_s$ ($\ell_0=0$) and the final load $\mathcal A(E)=\ell_m$.
--   3. A **randomized policy** is a probability space $(\Omega,\mu)$ and a deterministic policy $\mathcal A_\omega$ for each $\omega$, with $\omega\mapsto\mathcal A_\omega(E)$ measurable for every $E$. The adversary is oblivious, so $E$ does not depend on $\omega$. $\mathbb E[\ell^{\mathcal A}_k]$ and $\mathbb E[\mathcal A(E)]$ are the expectations over $\mu$.
--   4. **Water-filling** (Definition 4). For request $(N,q)$ on current load $\ell$, it allocates $x(i)=(\lambda-\ell(i))^+$ for $i\in N$ and $0$ otherwise. The water level is $\lambda=\sup\{\lambda:\sum_{i\in N}(\lambda-\ell(i))^+\le q\}$. For $N\neq\emptyset$ this is the unique solution of $\max_{x\in\Delta(N,q)}\min_{i\in N}(x(i)+\ell(i))$ (Observation 1). $\mathrm{WF}(E)$ is its final load on $E$.
--
--   **Formalization Note** Water-filling is defined by the water-level formula; the Observation 1 item proves (as a planned statement) that this is Definition 4's maximizer. The printed $\ell_{t-1}=\sum_{s\ge t-1}x_s$ is a typo for $\sum_{s\le t-1}x_s$.
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, p. 5 (Section 2.1.1), p. 6 (Section 2.1.2), p. 8 (Definition 4)

import Mathlib
import Definitions.hex_d4.hex_22.Def_WaterFillingMinimax_Model

/-!
# Non-anticipating allocation policies, their runs, and water-filling

Banerjee, Deo-Campo Vuong and Kleinberg, *Water-Filling is Universally Minimax Optimal*,
arXiv:2603.26893v1: Section 2.1.1 (p. 5, policies, `A(E)`, `ℓ_t`), Section 2.1.2 (p. 6, the
oblivious adversary and the randomness of `A`), Definition 4 (p. 8, water-filling).

* A history is the list `((N_1, q_1), x_1), …, ((N_{t-1}, q_{t-1}), x_{t-1})` of past requests and
  decisions, oldest first. A (deterministic) policy maps the history and the current request
  `(N_t, q_t)` to an allocation, so it is non-anticipating by construction: it never sees later
  requests. `IsPolicy A` asks the allocation to be feasible (`∈ Δ(N_t, q_t)`) for every playable
  request (non-empty `N_t`, `q_t > 0`) after every history.
* `runHist A E k` is the history after the first `k` rounds of `A` on `E`; `alloc A E t` is `x_t`;
  `loadAt A E k = ℓ_k = Σ_{s ≤ k} x_s` (1-based `k`, `ℓ_0 = 0`); `load A E = A(E) = ℓ_m`.
* A (possibly randomized) policy is a probability space `(Ω, μ)` and a deterministic policy
  `A ω` for every `ω` (a mixed policy), with `ω ↦ A_ω(E)` measurable for every sequence `E`
  (`IsRandPolicy`). The adversary is oblivious: `E` does not depend on `ω`.
  `expLoadAt μ A E k = E[ℓ^A_k]` and `expLoad μ A E = E[A(E)]` (Bochner integrals; loads are
  bounded by `Σ_t q_t`, so they are integrable).
* Water-filling (Definition 4): on arrival of `(N, q)` with current load `ℓ`, the allocation is
  `x(i) = (λ - ℓ(i))⁺` for `i ∈ N` and `0` outside `N`, where the water level
  `λ = sup {λ | Σ_{i ∈ N} (λ - ℓ(i))⁺ ≤ q}`. For `N ≠ ∅` and `q ≥ 0` this is the unique solution of
  Definition 4's program `max_{x ∈ Δ(N, q)} min_{i ∈ N} (x(i) + ℓ(i))` (Observation 1 states the
  link). Water-filling is deterministic and myopic. `WF E` is its final load `ℓ_m`.
-/

namespace WaterFillingMinimax

open Finset MeasureTheory

/-- A history: the past requests and the allocations made on them, oldest first. -/
abbrev History (n : ℕ) := List (Request n × (Fin n → ℝ))

/-- A deterministic non-anticipating allocation rule: history and current request ↦ allocation. -/
abbrev PolicyFn (n : ℕ) := History n → Request n → (Fin n → ℝ)

/-- `A` is a (deterministic) allocation policy (p. 5): after every history, its allocation for a
playable request `(N, q)` (non-empty `N`, `q > 0`) is feasible, i.e. lies in `Δ(N, q)`. -/
def IsPolicy {n : ℕ} (A : PolicyFn n) : Prop :=
  ∀ (h : History n) (r : Request n), r.Valid → A h r ∈ feasibleSet r.N r.q

/-- The history after the first `k` rounds of policy `A` on the sequence `E` (oldest first). -/
def runHist {n m : ℕ} (A : PolicyFn n) (E : Fin m → Request n) : ℕ → History n
  | 0 => []
  | k + 1 =>
    if hk : k < m then
      runHist A E k ++ [(E ⟨k, hk⟩, A (runHist A E k) (E ⟨k, hk⟩))]
    else runHist A E k

/-- `x_t`: the allocation of `A` on online node `t` of `E`. -/
def alloc {n m : ℕ} (A : PolicyFn n) (E : Fin m → Request n) (t : Fin m) : Fin n → ℝ :=
  A (runHist A E t.val) (E t)

/-- `ℓ_k = Σ_{s ≤ k} x_s` (1-based `k`; `ℓ_0 = 0`): the load after the first `k` arrivals. -/
def loadAt {n m : ℕ} (A : PolicyFn n) (E : Fin m → Request n) (k : ℕ) : Fin n → ℝ :=
  ∑ t ∈ univ.filter (fun t : Fin m => t.val < k), alloc A E t

/-- `A(E) = Σ_{t=1}^m x_t`: the final load vector of `A` on `E`. -/
def load {n m : ℕ} (A : PolicyFn n) (E : Fin m → Request n) : Fin n → ℝ :=
  ∑ t, alloc A E t

/-- A (possibly randomized) allocation policy on the probability space `(Ω, μ)`: a deterministic
policy `A ω` for every `ω` such that `ω ↦ A_ω(E)` is measurable for every request sequence `E`. -/
def IsRandPolicy {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (_μ : Measure Ω)
    (A : Ω → PolicyFn n) : Prop :=
  (∀ ω, IsPolicy (A ω)) ∧
    ∀ (m : ℕ) (E : Fin m → Request n), Measurable (fun ω => load (A ω) E)

/-- `E[ℓ^A_k]`: the expected load after `k` arrivals, over the randomness of `A`. -/
noncomputable def expLoadAt {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → PolicyFn n) (E : Fin m → Request n) (k : ℕ) : Fin n → ℝ :=
  fun i => ∫ ω, loadAt (A ω) E k i ∂μ

/-- `E[A(E)]`: the expected final load vector, over the randomness of `A`. -/
noncomputable def expLoad {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → PolicyFn n) (E : Fin m → Request n) : Fin n → ℝ :=
  fun i => ∫ ω, load (A ω) E i ∂μ

/-- The water level of water-filling for request `(N, q)` on current load `ℓ`:
`sup {λ | Σ_{i ∈ N} (λ - ℓ(i))⁺ ≤ q}`. -/
noncomputable def waterLevel {n : ℕ} (N : Finset (Fin n)) (q : ℝ) (ℓ : Fin n → ℝ) : ℝ :=
  sSup {lam : ℝ | ∑ i ∈ N, max (lam - ℓ i) 0 ≤ q}

open Classical in
/-- `WF(N, q, ℓ)` (Definition 4, p. 8): the water-filling allocation for request `(N, q)` on
current load `ℓ`: `(λ - ℓ(i))⁺` on `N` and `0` outside `N`, `λ` the water level. -/
noncomputable def wfStep {n : ℕ} (N : Finset (Fin n)) (q : ℝ) (ℓ : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if i ∈ N then max (waterLevel N q ℓ - ℓ i) 0 else 0

/-- The current load of a history: the sum of its allocations. -/
def histLoad {n : ℕ} (h : History n) : Fin n → ℝ :=
  (h.map Prod.snd).sum

/-- The water-filling policy (Definition 4): it allocates `WF(N_t, q_t, ℓ_{t-1})`, where
`ℓ_{t-1}` is the sum of its past allocations. -/
noncomputable def wfPolicy {n : ℕ} : PolicyFn n :=
  fun h r => wfStep r.N r.q (histLoad h)

/-- `WF(E) = ℓ_m` (Definition 4): the final water-filling load vector on `E`. -/
noncomputable def WF {n m : ℕ} (E : Fin m → Request n) : Fin n → ℝ :=
  load wfPolicy E

/-- The water-filling allocation `x_t` on online node `t` of `E`. -/
noncomputable def wfAlloc {n m : ℕ} (E : Fin m → Request n) (t : Fin m) : Fin n → ℝ :=
  alloc wfPolicy E t

end WaterFillingMinimax


