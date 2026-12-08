-- Prove2me | Definitions.hex_bb.hex_bd.Def_SustainedComplexity_Thermalization
-- name    : SustainedComplexity_Thermalization
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:27.101714+00:00
-- url     : https://prove2.me/theorems/bbbd22ee-e489-59e8-bc68-d59e7ce656d9
-- title:
--   Average subsystem entropy over a partition, temporal-thermal equivalence and weak eigenstate thermalization
-- statement:
--   1. (SM p. 25) A partition $\{A_m\}_{m=1}^M$ of the sites into nonempty disjoint regions, $\bar a=n/M$, $\bar S(\psi)=\frac1M\sum_mS(\psi_{A_m})$ with the von Neumann entropy in nats.
--   2. (Definition S6) $\psi$ satisfies $\varepsilon$-approximate temporal-thermal equivalence under $H$ on $A$ at inverse temperature $\beta$ if $\tfrac12\|\operatorname{tr}_{A^c}(\rho_d-g_\beta)\|_1\le\varepsilon$.
--   3. (Definition S7) $H$ satisfies the $(\varepsilon,\eta)$-weak ETH on $A$ with respect to $\{p_\mu\}$ if every Hermitian $O_A$ supported in $A$ with $\|O_A\|_{\rm op}\le1$ has $\Pr_{\mu\sim p}[|\langle\mu|O_A|\mu\rangle-\operatorname{tr}(O_Ag_\beta)|\ge\varepsilon]\le\eta$.
--
--   **Formalization Note** $S$ is the published `vnEntropy` (natural logarithm). $\rho_d$ and the eigenstates refer to a given orthonormal eigenbasis. Definition S6's range $0<\varepsilon<1$ is not built into the predicate (Lemma S13 produces the parameter $\eta+\varepsilon/2$).
-- source:
--   W. Lee, S. Pilatowsky-Cameo, S. Choi, Sustained growth of quantum circuit complexity in many-body Hamiltonian dynamics, arXiv:2609.26885v2, Sec. V B, SM p. 25 (PDF 34); Definition S6, SM p. 28 (PDF 37); Definition S7, SM p. 30 (PDF 39)

import Mathlib
import Definitions.hex_62.hex_97.Def_StationarityTest_Supplement_Entropy
import Definitions.hex_37.hex_5a.Def_SustainedComplexity_Qubits
import Definitions.hex_c0.hex_e9.Def_SustainedComplexity_Spectral
import Definitions.hex_d5.hex_cc.Def_SustainedComplexity_Lattice

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

noncomputable section

namespace SustainedComplexity

open Classical

/-!
# Average subsystem entropy, temporal-thermal equivalence and weak ETH

arXiv:2609.26885v2, Sec. V B (SM p. 25, PDF 34); Definition S6 (SM p. 28, PDF 37);
Definition S7 (SM p. 30, PDF 39).

The von Neumann entropy (natural logarithm) is the published `StationarityTest.Supplement.vnEntropy`
(`S(ρ) = −tr ρ log ρ` through the continuous functional calculus, generic in the index type).
-/

/-- The average subsystem entropy `S̄(ψ) = (1/M) ∑_{m=1}^M S(ψ_{A_m})` (nats) of a pure state over
the regions `A_1, …, A_M`. -/
def avgEntropy {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} (A : Fin M → Finset S)
    (ψ : Vec S) : ℝ :=
  (1 / (M : ℝ)) * ∑ m, StationarityTest.Supplement.vnEntropy (ptrace (A m) (ketbra ψ))

/-- `A_1, …, A_M` is a partition of the sites into nonempty regions. -/
def IsPartition {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ} (A : Fin M → Finset S) : Prop :=
  (∀ m, (A m).Nonempty) ∧ (∀ m m', m ≠ m' → Disjoint (A m) (A m')) ∧
    Finset.univ.biUnion A = Finset.univ

/-- ε-approximate temporal-thermal equivalence of `ψ` under `H` on `A` at inverse temperature `β`
(Definition S6): `½‖tr_{Aᶜ}(ρ_d − g_β)‖₁ ≤ ε`, with `ρ_d` the energy diagonal state of `ψ` for the
eigenbasis `u` of `H`. -/
def TemporalThermalEquiv {S : Type*} [Fintype S] [DecidableEq S] (ε β : ℝ) (H : Op S)
    (u : Config S → Config S → ℂ) (ψ : Vec S) (A : Finset S) : Prop :=
  traceNorm (ptrace A (diagState u ψ - gibbs β H)) / 2 ≤ ε

/-- The `(ε, η)`-weak eigenstate thermalization hypothesis on `A` with respect to the distribution
`p` over the eigenstates `u` of `H` at inverse temperature `β` (Definition S7): for every Hermitian
`O_A` supported in `A` with `‖O_A‖_op ≤ 1`,
`Pr_{μ∼p}[|⟨μ|O_A|μ⟩ − tr(O_A g_β)| ≥ ε] ≤ η`. -/
def WeakETH {S : Type*} [Fintype S] [DecidableEq S] (ε η β : ℝ) (H : Op S)
    (u : Config S → Config S → ℂ) (A : Finset S) (p : Config S → ℝ) : Prop :=
  ∀ O : Op A, O.IsHermitian → opNorm O ≤ 1 →
    ∑ μ ∈ Finset.univ.filter (fun μ =>
        ε ≤ ‖expect (u μ) (embedOp A O) - (embedOp A O * gibbs β H).trace‖), p μ ≤ η

end SustainedComplexity


