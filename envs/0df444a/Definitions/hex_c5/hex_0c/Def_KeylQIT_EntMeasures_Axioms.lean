-- Prove2me | Definitions.hex_c5.hex_0c.Def_KeylQIT_EntMeasures_Axioms
-- name    : KeylQIT_EntMeasures_Axioms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:22:09.698917+00:00
-- url     : https://prove2.me/theorems/c50cd3d4-ac15-5cbd-9dea-00cf9a301576
-- title:
--   Axioms E0–E5c for entanglement measures (Subsection 5.1.1)
-- statement:
--   For an entanglement measure $E$ (a family of real functions on the states of all finite dimensional bipartite systems; published `DHRUniq.BipartiteFunctional`), with states = density matrices:
--
--   * **E0** $E(\rho)\ge0$.
--   * **E1** $E$ vanishes on separable states, and $E(\sigma)\le E(\rho)=\log_2 d$ for $\rho,\sigma\in\mathcal S(\mathcal H\otimes\mathcal H)$, $d=\dim\mathcal H$, $\rho$ maximally entangled.
--   * **E2** $E(T(\rho))\le E(\rho)$ for all states $\rho$ and LOCC channels $T$ (published `WildeQIT.EntManip.IsLOCC`).
--   * **E2a** $E((U\otimes V)\rho(U\otimes V)^*)=E(\rho)$ for unitaries $U,V$.
--   * **E3** $E(\lambda\rho+(1-\lambda)\sigma)\le\lambda E(\rho)+(1-\lambda)E(\sigma)$, $0\le\lambda\le1$.
--   * **E4** (5.1) for $\rho_N,\sigma_N\in\mathcal S(\mathcal H_N\otimes\mathcal H_N)$ with $\|\rho_N-\sigma_N\|_1\to0$: $(E(\rho_N)-E(\sigma_N))/(1+\log_2\dim\mathcal H_N)\to0$.
--   * **E5** $E(\sigma\otimes\rho)=E(\sigma)+E(\rho)$ for $\rho,\sigma\in\mathcal S(\mathcal H\otimes\mathcal K)$.
--   * **E5a** $E(\rho\otimes\sigma)\le E(\rho)+E(\sigma)$.
--   * **E5b** $N^{-1}E(\rho^{\otimes N})=E(\rho)$, $N\ge1$.
--   * **E5c** (5.2) the limit $\lim_N E(\rho^{\otimes N})/N$ exists.
--
--   Tensor products are reshuffled with Alice's factors first (`bipTensor`, published `DHRUniq.tensorPowMat`); the trace norm is the published `WildeQIT.traceNorm`.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Subsection 5.1.1, Axioms E0–E5c, pp. 62–64

import Mathlib
import Definitions.hex_0b.hex_a9.Def_DHRUniq_BipartiteFunctional
import Definitions.hex_13.hex_fd.Def_DHRUniq_tensorPowMat
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState
import Definitions.hex_cf.hex_ba.Def_KeylQIT_EntMeasures_IsSeparable
import Definitions.hex_bb.hex_6f.Def_KeylQIT_EntMeasures_IsMaxEntVec
import Definitions.hex_3e.hex_34.Def_KeylQIT_EntMeasures_bipTensor

open Filter Topology
open scoped Kronecker Matrix

namespace KeylQIT.EntMeasures

/-!
# Axioms E0–E5c for entanglement measures (Keyl, arXiv:quant-ph/0202122v1, Subsection 5.1.1)

Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1, pp. 62–64.
An entanglement measure is a family of functions `E`, one on the state space `S(H ⊗ K)` of every
finite dimensional bipartite system (p. 62). It is the published `DHRUniq.BipartiteFunctional`:
one real function on the matrices over `a × b` for all finite types `a` (Alice, `H = ℂ^a`) and
`b` (Bob, `K = ℂ^b`). Every axiom below reads `E` only at states (density matrices, the published
`WildeQIT.IsDensityOperator`). Tensor powers `ρ^{⊗N}` are reshuffled so that all of Alice's
factors come first (p. 62): `ρ^{⊗N}` is the published `DHRUniq.tensorPowMat ρ N` on
`(Fin N → a) × (Fin N → b)`. LOCC channels (Subsection 3.2.6) are the published
`WildeQIT.EntManip.IsLOCC` (Schrödinger picture `T*`). The trace norm is the published
`WildeQIT.traceNorm`.
-/

/-- **Axiom E0** (p. 62): `E` assigns to each state `ρ` of a finite dimensional bipartite system
a positive real number `E(ρ) ∈ ℝ⁺` (here `ℝ⁺ = [0, ∞)`, since E1 makes `E` vanish on separable
states). -/
def AxiomE0 (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ), WildeQIT.IsDensityOperator ρ → 0 ≤ E ρ

/-- **Axiom E1 (Normalization)** (p. 62): `E` vanishes on separable states and takes its maximum
on maximally entangled states: `E(σ) ≤ E(ρ) = log₂(d)` for `ρ, σ ∈ S(H ⊗ H)`, `d = dim H`, `ρ`
maximally entangled. -/
def AxiomE1 (E : DHRUniq.BipartiteFunctional) : Prop :=
  (∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (σ : Matrix (a × b) (a × b) ℂ), IsSeparable σ → E σ = 0) ∧
    ∀ ⦃a : Type⦄ [Fintype a] [DecidableEq a] (Ω : a × a → ℂ) (σ : Matrix (a × a) (a × a) ℂ),
      IsMaxEntVec Ω → WildeQIT.IsDensityOperator σ →
        E σ ≤ E (ObliviousRSP.pureState Ω) ∧
          E (ObliviousRSP.pureState Ω) = Real.logb 2 (Fintype.card a)

/-- **Axiom E2 (LOCC monotonicity)** (p. 63): `E[T(ρ)] ≤ E(ρ)` for all states `ρ` and all LOCC
channels `T` (between any finite dimensional bipartite systems). -/
def AxiomE2 (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ ⦃a b a' b' : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (T : Matrix (a × b) (a × b) ℂ → Matrix (a' × b') (a' × b') ℂ),
    WildeQIT.EntManip.IsLOCC T →
      ∀ ρ : Matrix (a × b) (a × b) ℂ, WildeQIT.IsDensityOperator ρ → E (T ρ) ≤ E ρ

/-- **Axiom E2a (Local unitary invariance)** (p. 63): `E(U ⊗ V ρ U* ⊗ V*) = E(ρ)` for all states
`ρ` and all unitaries `U`, `V`. -/
def AxiomE2a (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (U : Matrix a a ℂ) (V : Matrix b b ℂ),
    WildeQIT.IsDensityOperator ρ → U ∈ Matrix.unitaryGroup a ℂ → V ∈ Matrix.unitaryGroup b ℂ →
      E ((U ⊗ₖ V) * ρ * (U ⊗ₖ V)ᴴ) = E ρ

/-- **Axiom E3 (Convexity)** (p. 63): `E(λρ + (1 − λ)σ) ≤ λE(ρ) + (1 − λ)E(σ)` for two states
`ρ, σ` and `0 ≤ λ ≤ 1`. -/
def AxiomE3 (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ σ : Matrix (a × b) (a × b) ℂ) (t : ℝ),
    WildeQIT.IsDensityOperator ρ → WildeQIT.IsDensityOperator σ → 0 ≤ t → t ≤ 1 →
      E (((t : ℂ)) • ρ + ((1 - t : ℝ) : ℂ) • σ) ≤ t * E ρ + (1 - t) * E σ

/-- **Axiom E4 (Continuity)** (p. 63, (5.1)): for a sequence of Hilbert spaces `H_N`, `N ∈ ℕ`,
and two sequences of states `ρ_N, σ_N ∈ S(H_N ⊗ H_N)` with `lim ‖ρ_N − σ_N‖₁ = 0`,
`lim_{N→∞} (E(ρ_N) − E(σ_N)) / (1 + log₂(dim H_N)) = 0`.

**Formalization Note** `H_N = ℂ^{h N}` for a sequence of finite types `h N`. -/
def AxiomE4 (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ (h : ℕ → Type) [∀ N, Fintype (h N)] [∀ N, DecidableEq (h N)]
    (ρ σ : ∀ N, Matrix (h N × h N) (h N × h N) ℂ),
    (∀ N, WildeQIT.IsDensityOperator (ρ N)) → (∀ N, WildeQIT.IsDensityOperator (σ N)) →
    Tendsto (fun N => WildeQIT.traceNorm (ρ N - σ N)) atTop (𝓝 0) →
      Tendsto (fun N => (E (ρ N) - E (σ N)) / (1 + Real.logb 2 (Fintype.card (h N))))
        atTop (𝓝 0)

/-- **Axiom E5 (Additivity)** (p. 63): for any pair of two-partite states `ρ, σ ∈ S(H ⊗ K)`,
`E(σ ⊗ ρ) = E(σ) + E(ρ)` (tensor factors reshuffled, `bipTensor`). -/
def AxiomE5 (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ σ : Matrix (a × b) (a × b) ℂ),
    WildeQIT.IsDensityOperator ρ → WildeQIT.IsDensityOperator σ →
      E (bipTensor σ ρ) = E σ + E ρ

/-- **Axiom E5a (Subadditivity)** (p. 63): for any pair of states `ρ, σ`,
`E(ρ ⊗ σ) ≤ E(ρ) + E(σ)`. -/
def AxiomE5a (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ ⦃a b a' b' : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype a'] [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (ρ : Matrix (a × b) (a × b) ℂ) (σ : Matrix (a' × b') (a' × b') ℂ),
    WildeQIT.IsDensityOperator ρ → WildeQIT.IsDensityOperator σ →
      E (bipTensor ρ σ) ≤ E ρ + E σ

/-- **Axiom E5b (Weak additivity)** (p. 63): for any state `ρ` of a bipartite system,
`N⁻¹ E(ρ^{⊗N}) = E(ρ)`, for `N = 1, 2, …`. -/
def AxiomE5b (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ), WildeQIT.IsDensityOperator ρ →
      ∀ N : ℕ, 1 ≤ N → (N : ℝ)⁻¹ * E (DHRUniq.tensorPowMat ρ N) = E ρ

/-- **Axiom E5c (Existence of a regularization)** (p. 64, (5.2)): for each state `ρ` the limit
`E^∞(ρ) = lim_{N→∞} E(ρ^{⊗N}) / N` exists. -/
def AxiomE5c (E : DHRUniq.BipartiteFunctional) : Prop :=
  ∀ ⦃a b : Type⦄ [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ), WildeQIT.IsDensityOperator ρ →
      ∃ L : ℝ, Tendsto (fun N : ℕ => E (DHRUniq.tensorPowMat ρ N) / N) atTop (𝓝 L)

end KeylQIT.EntMeasures


