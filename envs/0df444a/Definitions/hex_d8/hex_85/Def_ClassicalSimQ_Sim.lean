-- Prove2me | Definitions.hex_d8.hex_85.Def_ClassicalSimQ_Sim
-- name    : ClassicalSimQ_Sim
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:20.613199+00:00
-- url     : https://prove2.me/theorems/d885080c-69a3-55e9-94d0-5ddc1a45dfcd
-- title:
--   Exact classical simulation of quantum communication (Definition A.1)
-- statement:
--   Fix $d_Q,d_C\in\mathbb N$. **$d_Q$-dimensional quantum communication admits a classical simulation with message dimension $d_C$** if there exist
--
--   1. a probability space $(\Lambda,\Sigma_\Lambda,\mu)$ of shared randomness, with no restriction beyond measurability;
--   2. an encoder $p_A(c\mid\rho,\lambda)$, $c\in[d_C]$, $\rho\in S_{d_Q}$, and for **every** $n\ge1$ a decoder $p_B(b\mid M,c,\lambda)$, $b\in[n]$, $M\in M_{d_Q,n}$, all nonnegative with $\sum_c p_A(c\mid\rho,\lambda)=1$ and $\sum_b p_B(b\mid M,c,\lambda)=1$;
--   3. joint measurability of $(\rho,\lambda)\mapsto p_A(c\mid\rho,\lambda)$ for $\mathcal B(S_{d_Q})\otimes\Sigma_\Lambda$ and of $(M,\lambda)\mapsto p_B(b\mid M,c,\lambda)$ for $\mathcal B(M_{d_Q,n})\otimes\Sigma_\Lambda$;
--   4. exact reproduction of the quantum statistics: for every $n\ge1$, $\rho$, $M$ and $b$,
--   $$
--   \operatorname{tr}(\rho M_b)=\int_\Lambda\sum_{c=1}^{d_C}p_A(c\mid\rho,\lambda)\,p_B(b\mid M,c,\lambda)\,d\mu(\lambda).
--   $$
--
--   One encoder and one shared-randomness space serve all numbers of outcomes at once. A message alphabet of size $d_C$ is encoded with $\lceil\log_2 d_C\rceil$ bits.
--
--   **Formalization Note** `ClassicalSim dQ dC` bundles the data; `Sim dQ dC` says it is nonempty. $\Lambda$ is a type in an arbitrary universe. The decoder is a function of $n\in\mathbb N$, and every condition on it is imposed for $n\ge1$ as in the source. The trace is compared, as a complex number, with the real integral. Since the integrand is measurable with values in $[0,1]$, the integral is the genuine Lebesgue integral.
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, App. A.2, Definition A.1, p. 14, Eqs. (47)-(53)

import Mathlib
import Definitions.hex_d7.hex_f9.Def_ClassicalSimQ_QuantumSpaces

open MeasureTheory

namespace ClassicalSimQ

universe u

/-!
# Classical simulation of quantum communication (Definition A.1)

de Gois, Santos and Vieira, arXiv:2609.04182v1, App. A.2, Definition A.1, p. 14, Eqs. (47)–(53).

A `ClassicalSim dQ dC` consists of
1. a probability space `(Λ, Σ_Λ, μ)` of shared randomness (no restriction beyond measurability);
2. an encoder `p_A(c | ρ, λ)` (`c ∈ [d_C]`, `ρ ∈ S_{d_Q}`) and, for **every** `n ≥ 1`, a decoder
   `p_B(b | M, c, λ)` (`b ∈ [n]`, `M ∈ M_{d_Q,n}`), nonnegative and normalised (Eqs. (49)–(50));
3. joint measurability of `(ρ, λ) ↦ p_A(c | ρ, λ)` and `(M, λ) ↦ p_B(b | M, c, λ)` for the
   product of the Borel σ-algebra and `Σ_Λ` (Eqs. (51)–(52));
4. exact reproduction `tr(ρ M_b) = ∫_Λ ∑_c p_A(c | ρ, λ) p_B(b | M, c, λ) dμ(λ)` for every
   `n ≥ 1`, `ρ`, `M` and `b` (Eq. (53)).

`Sim dQ dC` says that such a simulation exists.

**Formalization Note.** `Λ` is a type in an arbitrary universe `u`; `[n]` and `[d_C]` are `Fin n`
and `Fin dC`. The decoder field `pB n` is a function for every `n : ℕ`; every condition on it is
required for `n ≥ 1`, as in the source (for `n = 0` there are no outcomes). The trace is compared
in `ℂ` with the real integral (so the identity also asserts that `tr(ρ M_b)` is real, which holds
for positive semidefinite `ρ` and `M_b`). Since the integrand takes values in `[0, 1]` and is
measurable, the Bochner integral is the genuine one.
-/

/-- An exact classical simulation of `dQ`-dimensional quantum communication with classical
message dimension `dC` (Definition A.1). -/
structure ClassicalSim (dQ dC : ℕ) : Type (u + 1) where
  /-- The shared-randomness space `Λ`. -/
  Λ : Type u
  /-- Its σ-algebra `Σ_Λ`. -/
  [mΛ : MeasurableSpace Λ]
  /-- The distribution `μ` of the shared randomness. -/
  μ : Measure Λ
  [isProb : IsProbabilityMeasure μ]
  /-- Encoder `p_A(c | ρ, λ)` (Eq. (47)). -/
  pA : Fin dC → State dQ → Λ → ℝ
  /-- Decoders `p_B(b | M, c, λ)`, one for each number of outcomes `n` (Eq. (48)). -/
  pB : (n : ℕ) → Fin n → POVM dQ n → Fin dC → Λ → ℝ
  /-- Eq. (49), positivity. -/
  pA_nonneg : ∀ c ρ l, 0 ≤ pA c ρ l
  /-- Eq. (49), normalisation. -/
  pA_sum : ∀ ρ l, ∑ c, pA c ρ l = 1
  /-- Eq. (50), positivity. -/
  pB_nonneg : ∀ n, 1 ≤ n → ∀ b M c l, 0 ≤ pB n b M c l
  /-- Eq. (50), normalisation. -/
  pB_sum : ∀ n, 1 ≤ n → ∀ M c l, ∑ b, pB n b M c l = 1
  /-- Eq. (51): `(ρ, λ) ↦ p_A(c | ρ, λ)` is `B(S_{d_Q}) ⊗ Σ_Λ`-measurable. -/
  pA_meas : ∀ c, Measurable (fun q : State dQ × Λ => pA c q.1 q.2)
  /-- Eq. (52): `(M, λ) ↦ p_B(b | M, c, λ)` is `B(M_{d_Q,n}) ⊗ Σ_Λ`-measurable. -/
  pB_meas : ∀ n, 1 ≤ n → ∀ b c, Measurable (fun q : POVM dQ n × Λ => pB n b q.1 c q.2)
  /-- Eq. (53): exact reproduction of the Born probabilities `tr(ρ M_b)`. -/
  exact : ∀ n, 1 ≤ n → ∀ (ρ : State dQ) (M : POVM dQ n) (b : Fin n),
    (ρ.1 * M.1 b).trace = ((∫ l, ∑ c, pA c ρ l * pB n b M c l ∂μ : ℝ) : ℂ)

attribute [instance] ClassicalSim.mΛ ClassicalSim.isProb

/-- `dQ`-dimensional quantum communication admits an exact classical simulation with message
dimension `dC` (Definition A.1), with shared randomness in universe `u`. -/
def Sim (dQ dC : ℕ) : Prop := Nonempty (ClassicalSim.{u} dQ dC)

end ClassicalSimQ


