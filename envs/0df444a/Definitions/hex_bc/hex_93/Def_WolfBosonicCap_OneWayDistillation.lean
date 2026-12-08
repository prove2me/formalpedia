-- Prove2me | Definitions.hex_bc.hex_93.Def_WolfBosonicCap_OneWayDistillation
-- name    : WolfBosonicCap_OneWayDistillation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:25:45.858951+00:00
-- url     : https://prove2.me/theorems/bc930fc7-3910-5a0c-85cf-33e181eae1e4
-- title:
--   One-way distillable entanglement $D_\leftarrow$ (Bob $\to$ Alice)
-- statement:
--   Let $\rho$ be a state of Alice $\otimes$ Bob.
--
--   1. **Copies.** $\rho^{\otimes n}$ is regrouped as Alice's $n$ copies $\otimes$ Bob's $n$ copies.
--   2. **One-way LOCC from Bob to Alice.** Bob applies an instrument with countably many outcomes $x$: a channel $\Lambda$ from his system to $\mathbb C^{2^k}\otimes\ell^2(\mathbb N)$, followed by reading the classical register. Its $x$-th diagonal block $B_x$ is completely positive, and $\sum_xB_x$ is trace preserving. Bob sends $x$, and Alice applies a channel $A_x$. The output is $\sum_x(A_x\otimes B_x)(\rho^{\otimes n})$ on $k$ qubit pairs.
--   3. **Achievable rates.** $R\ge0$ is achievable if for every $\varepsilon>0$ and all large $n$ some such protocol produces $\lfloor nR\rfloor$ qubit pairs with fidelity $\langle\Phi|\cdot|\Phi\rangle\ge1-\varepsilon$, where $\Phi$ is the maximally entangled state.
--   4. **Distillable entanglement.** $D_\leftarrow(\rho)$ is the supremum of the achievable rates, in $[0,\infty]$.
--
--   **Formalization Note** The paper (p. 2) uses the notion of [10] without a formal definition. Instruments with continuous outcome sets are replaced by countable ones; this changes no rate, because the rate only requires fidelity tending to $1$ and a measurable family of corrections can be approximated by countably valued ones with arbitrarily small loss of fidelity.
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, p. 2 (D←, one-way communication from Bob to Alice)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33

/-!
# One-way distillable entanglement `D←`

Wolf, Pérez-García, Giedke, *Quantum Capacities of Bosonic Channels*, arXiv:quant-ph/0606132v1,
p. 2: "`D←(ρ_T)` is the distillable entanglement under protocols with one-way communication (from
Bob to Alice)".

A bipartite operator is an array on `ℓ²(IA × IB)`, Alice first.

* `nCopies ρ n = ρ^{⊗n}`, regrouped as Alice's `n` copies ⊗ Bob's `n` copies.
* A one-way LOCC protocol from Bob to Alice: Bob applies an instrument with countably many
  outcomes `x ∈ ℕ`, given as a channel `Λ` from his system to `JB ⊗ ℓ²(ℕ)` followed by reading
  the classical register (the `x`-th diagonal block `B_x` of `Λ`, a completely positive map with
  `∑ₓ B_x` trace preserving); he sends `x`; Alice applies the channel `A_x`. Output
  `∑ₓ (A_x ⊗ B_x)(ρ^{⊗n})` (`oneWayOutput`).
* `maxEntOverlap k ω = ⟨Φ_k|ω|Φ_k⟩`, `Φ_k` the maximally entangled state of `k` qubit pairs.
* `IsOneWayAchievable ρ R`: for every `ε > 0` and all large `n` there is such a protocol on
  `ρ^{⊗n}` producing `⌊nR⌋` ebits with fidelity at least `1 − ε`.
* `oneWayDistillable ρ = D←(ρ)`: the supremum of the achievable rates, in `[0, ∞]`.
-/

noncomputable section

open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClassChannel tensorApply)

namespace WolfBosonicCap

/-- Basis labels of `k` qubits. -/
abbrev Qubits (k : ℕ) := Fin k → Fin 2

/-- `ρ^{⊗n}` regrouped as (Alice's `n` copies) ⊗ (Bob's `n` copies). -/
def nCopies {IA IB : Type} (ρ : Matrix (IA × IB) (IA × IB) ℂ) (n : ℕ) :
    Matrix ((Fin n → IA) × (Fin n → IB)) ((Fin n → IA) × (Fin n → IB)) ℂ :=
  fun p q => ∏ i, ρ (p.1 i, p.2 i) (q.1 i, q.2 i)

/-- `(id ⊗ Λ)(X)`: a map `Λ` applied to Bob's (second) factor, on every block. -/
def applySecond {IA IB JB : Type} (Λ : Matrix IB IB ℂ → Matrix JB JB ℂ)
    (X : Matrix (IA × IB) (IA × IB) ℂ) : Matrix (IA × JB) (IA × JB) ℂ :=
  fun p q => Λ (fun b b' => X (p.1, b) (q.1, b')) p.2 q.2

/-- The block of outcome `x` of the classical register `ℓ²(ℕ)` on Bob's side. -/
def outcomeBlock {IA JB : Type} (x : ℕ) (Z : Matrix (IA × (JB × ℕ)) (IA × (JB × ℕ)) ℂ) :
    Matrix (IA × JB) (IA × JB) ℂ :=
  fun p q => Z (p.1, (p.2, x)) (q.1, (q.2, x))

/-- Output `∑ₓ (A_x ⊗ B_x)(X)` of the one-way protocol (Bob's instrument `Λ`, Alice's
corrections `A_x`). -/
def oneWayOutput {IA IB JA JB : Type} (Λ : Matrix IB IB ℂ → Matrix (JB × ℕ) (JB × ℕ) ℂ)
    (A : ℕ → Matrix IA IA ℂ → Matrix JA JA ℂ) (X : Matrix (IA × IB) (IA × IB) ℂ) :
    Matrix (JA × JB) (JA × JB) ℂ :=
  fun p q => ∑' x : ℕ, tensorApply (A x) (outcomeBlock x (applySecond Λ X)) p q

/-- Fidelity `⟨Φ_k|ω|Φ_k⟩` with `Φ_k = 2^{−k/2} ∑_q |q⟩|q⟩`, `k` qubit pairs. -/
def maxEntOverlap (k : ℕ) (ω : Matrix (Qubits k × Qubits k) (Qubits k × Qubits k) ℂ) : ℝ :=
  (((2 : ℂ) ^ k)⁻¹ * ∑ q : Qubits k, ∑ q' : Qubits k, ω (q, q) (q', q')).re

/-- `R ≥ 0` is an achievable rate of entanglement distillation from `ρ` by one-way LOCC from Bob to
Alice. -/
def IsOneWayAchievable {IA IB : Type} (ρ : Matrix (IA × IB) (IA × IB) ℂ) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (Λ : Matrix (Fin n → IB) (Fin n → IB) ℂ →
          Matrix (Qubits ⌊n * R⌋₊ × ℕ) (Qubits ⌊n * R⌋₊ × ℕ) ℂ)
      (A : ℕ → Matrix (Fin n → IA) (Fin n → IA) ℂ →
          Matrix (Qubits ⌊n * R⌋₊) (Qubits ⌊n * R⌋₊) ℂ),
      IsTraceClassChannel Λ ∧ (∀ x, IsTraceClassChannel (A x)) ∧
        1 - ε ≤ maxEntOverlap ⌊n * R⌋₊ (oneWayOutput Λ A (nCopies ρ n))

/-- One-way (Bob → Alice) distillable entanglement `D←(ρ)`, the supremum of achievable rates
(`R = 0` is always achievable). -/
def oneWayDistillable {IA IB : Type} (ρ : Matrix (IA × IB) (IA × IB) ℂ) : EReal :=
  ⨆ (R : ℝ) (_ : IsOneWayAchievable ρ R), (R : EReal)

end WolfBosonicCap


