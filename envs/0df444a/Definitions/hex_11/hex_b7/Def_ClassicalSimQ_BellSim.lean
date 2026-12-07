-- Prove2me | Definitions.hex_11.hex_b7.Def_ClassicalSimQ_BellSim
-- name    : ClassicalSimQ_BellSim
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:21.871481+00:00
-- url     : https://prove2.me/theorems/11b789e1-e730-542e-86e2-57aad9e4fd22
-- title:
--   Classical simulation of local measurements on a bipartite state (Definition A.3)
-- statement:
--   Fix $d_A,d_B,d_C\in\mathbb N$ and a state $\rho_{AB}$ on $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$. **Local measurements on $\rho_{AB}$ admit a classical simulation with message dimension $d_C$** if there exist
--
--   1. a probability space $(\Lambda,\Sigma_\Lambda,\mu)$;
--   2. for every $n_A\ge1$ responses $p_A(a,c\mid M^A,\lambda)$, $a\in[n_A]$, $c\in[d_C]$, $M^A\in M_{d_A,n_A}$, nonnegative with $\sum_a\sum_c p_A=1$, and for every $n_B\ge1$ responses $p_B(b\mid M^B,c,\lambda)$, $b\in[n_B]$, $M^B\in M_{d_B,n_B}$, nonnegative with $\sum_b p_B=1$;
--   3. joint measurability in $(M^A,\lambda)$ and in $(M^B,\lambda)$;
--   4. for all $n_A,n_B\ge1$, all local POVMs and all outcomes,
--   $$
--   \operatorname{tr}\big[\rho_{AB}(M^A_a\otimes M^B_b)\big]=\int_\Lambda\sum_{c=1}^{d_C}p_A(a,c\mid M^A,\lambda)\,p_B(b\mid M^B,c,\lambda)\,d\mu(\lambda).
--   $$
--
--   Alice outputs $a$ and a message $c$; Bob outputs $b$ from $c$, his measurement and $\lambda$. The case $d_C=1$ is a Bell-local model.
--
--   **Formalization Note** $\mathbb C^{d_A}\otimes\mathbb C^{d_B}$ is indexed by `Fin dA × Fin dB` and $M^A_a\otimes M^B_b$ is the Kronecker product in the same ordering. The definition accepts any matrix $\rho_{AB}$; every statement supplies a state. $\Lambda$ lives in an arbitrary universe; conditions on the responses are imposed for $n_A,n_B\ge1$.
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, App. A.3, Definition A.3, pp. 15-16, Eqs. (59)-(65)

import Mathlib
import Definitions.hex_d7.hex_f9.Def_ClassicalSimQ_QuantumSpaces

open MeasureTheory
open scoped Kronecker

namespace ClassicalSimQ

universe u

/-!
# Classical simulation of local measurements on a bipartite state (Definition A.3)

de Gois, Santos and Vieira, arXiv:2609.04182v1, App. A.3, Definition A.3, pp. 15–16,
Eqs. (59)–(65).

For a state `ρ_AB` on `ℂ^{d_A} ⊗ ℂ^{d_B}`, a `BellSim dA dB dC ρAB` consists of
1. a probability space `(Λ, Σ_Λ, μ)`;
2. for every `n_A ≥ 1` responses `p_A(a, c | M^A, λ)` (`a ∈ [n_A]`, `c ∈ [d_C]`,
   `M^A ∈ M_{d_A,n_A}`), nonnegative and summing to one over `(a, c)` (Eq. (61)), and for every
   `n_B ≥ 1` responses `p_B(b | M^B, c, λ)` (`b ∈ [n_B]`), nonnegative and summing to one over `b`
   (Eq. (62));
3. joint measurability in `(M^A, λ)` and `(M^B, λ)` (Eqs. (63)–(64));
4. exact reproduction `tr[ρ_AB (M^A_a ⊗ M^B_b)] = ∫ ∑_c p_A(a, c | M^A, λ) p_B(b | M^B, c, λ) dμ`
   for all `n_A, n_B ≥ 1`, all local POVMs and all outcomes (Eq. (65)).

`SimBell dA dB dC ρAB` says that such a simulation exists; `d_C = 1` is a Bell-local model.

**Formalization Note.** `ℂ^{d_A} ⊗ ℂ^{d_B}` is indexed by `Fin dA × Fin dB` (first component =
Alice), and `M^A_a ⊗ M^B_b` is the Kronecker product `⊗ₖ` in the same ordering. The definition
takes any matrix `ρAB`; the statements that use it supply a state (`IsState`). `Λ` lives in an
arbitrary universe `u`; outcome sets are `Fin n`. The trace is compared in `ℂ` with the real
integral.
-/

/-- An exact classical simulation, with one-way communication of dimension `dC` from Alice to Bob,
of all finite-outcome local measurements on `ρAB` (Definition A.3). -/
structure BellSim (dA dB dC : ℕ) (ρAB : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Type (u + 1) where
  /-- The shared-randomness space `Λ`. -/
  Λ : Type u
  [mΛ : MeasurableSpace Λ]
  /-- The distribution `μ` of the shared randomness. -/
  μ : Measure Λ
  [isProb : IsProbabilityMeasure μ]
  /-- Alice's responses `p_A(a, c | M^A, λ)` for `n_A` outcomes (Eq. (59)). -/
  pA : (nA : ℕ) → Fin nA → Fin dC → POVM dA nA → Λ → ℝ
  /-- Bob's responses `p_B(b | M^B, c, λ)` for `n_B` outcomes (Eq. (60)). -/
  pB : (nB : ℕ) → Fin nB → POVM dB nB → Fin dC → Λ → ℝ
  /-- Eq. (61), positivity. -/
  pA_nonneg : ∀ nA, 1 ≤ nA → ∀ a c MA l, 0 ≤ pA nA a c MA l
  /-- Eq. (61), normalisation over `(a, c)`. -/
  pA_sum : ∀ nA, 1 ≤ nA → ∀ MA l, ∑ a, ∑ c, pA nA a c MA l = 1
  /-- Eq. (62), positivity. -/
  pB_nonneg : ∀ nB, 1 ≤ nB → ∀ b MB c l, 0 ≤ pB nB b MB c l
  /-- Eq. (62), normalisation over `b`. -/
  pB_sum : ∀ nB, 1 ≤ nB → ∀ MB c l, ∑ b, pB nB b MB c l = 1
  /-- Eq. (63). -/
  pA_meas : ∀ nA, 1 ≤ nA → ∀ a c, Measurable (fun q : POVM dA nA × Λ => pA nA a c q.1 q.2)
  /-- Eq. (64). -/
  pB_meas : ∀ nB, 1 ≤ nB → ∀ b c, Measurable (fun q : POVM dB nB × Λ => pB nB b q.1 c q.2)
  /-- Eq. (65): exact reproduction of `tr[ρ_AB (M^A_a ⊗ M^B_b)]`. -/
  exact : ∀ nA, 1 ≤ nA → ∀ nB, 1 ≤ nB → ∀ (MA : POVM dA nA) (MB : POVM dB nB)
    (a : Fin nA) (b : Fin nB),
    (ρAB * (MA.1 a ⊗ₖ MB.1 b)).trace =
      ((∫ l, ∑ c, pA nA a c MA l * pB nB b MB c l ∂μ : ℝ) : ℂ)

attribute [instance] BellSim.mΛ BellSim.isProb

/-- Local measurements on `ρAB` admit an exact classical simulation with message dimension `dC`
(Definition A.3), with shared randomness in universe `u`. -/
def SimBell (dA dB dC : ℕ) (ρAB : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop :=
  Nonempty (BellSim.{u} dA dB dC ρAB)

end ClassicalSimQ


