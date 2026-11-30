-- Prove2me | Definitions.hex_0c.hex_53.Def_QFairEx_UnclonableStates
-- name    : QFairEx_UnclonableStates
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-30T16:40:13.545313+00:00
-- url     : https://prove2.me/theorems/0c530259-b82c-5c26-b745-b3e2ed44bcb4
-- title:
--   Unclonable states with projective verification (Definition 4.13) and security against fail-stop adversaries (Definition 4.3)
-- statement:
--   **Unclonable states (Definition 4.13).** A family of unclonable states consists of qpt algorithms $(\mathsf{Gen},\mathsf{Ver})$. $\mathsf{Gen}(1^\kappa)$ returns a pure state $|\psi\rangle$ and a classical label $\ell$, both of polynomial size; $\mathsf{Ver}(\rho,\ell)$ returns a decision and a residual state. Following §4.3.2, $\mathsf{Ver}(\cdot,\ell)$ is the projective measurement $\{\Pi_\ell,I-\Pi_\ell\}$ with its post-measurement state.
--
--   `UnclonableScheme` records, for every $\kappa$: the number of qubits $n(\kappa)$, the label length $L(\kappa)$, the finitely many outcomes $j$ of $\mathsf{Gen}$ with their probabilities $p_j$, states $|\psi_j\rangle$ and labels $\ell_j$, and the projectors $\Pi_\ell$. `IsUnclonableFamily` asks for:
--
--   - **Well-formedness**: $p$ is a probability distribution, each $|\psi_j\rangle$ is a unit vector, each $\Pi_\ell$ is an orthogonal projector.
--   - **Efficiency**: a uniform polynomial-time circuit family outputs the label and the state with the law of $\mathsf{Gen}$, and another maps $(\ell,\rho)$ to the decision and the post-measurement state.
--   - **Correctness and nondisturbance**: for a negligible $\eta$, $\Pr[v=\mathsf{acc}]\ge1-\eta(\kappa)$ and $\mathbb E\langle\psi|\sigma|\psi\rangle\ge1-\eta(\kappa)$. With $a=\langle\psi|\Pi_\ell|\psi\rangle$, the second quantity is $\mathbb E[a^2+(1-a)^2]$.
--   - **Unclonability**: every family of circuits of polynomially bounded width and size that receives $(1^\kappa,\ell,|\psi\rangle)$ and returns two registers makes both tests $\mathsf{Ver}(\cdot,\ell)$ accept with negligible probability. The two registers may be entangled.
--
--   **Security against fail-stop adversaries (Definition 4.3)**, for a protocol of the computational setting and the family of verification pairs with labels $\ell_0,\ell_1$ in the support of $\mathsf{Gen}$: there is a negligible $\varepsilon$ such that, for every $\kappa$, all such labels and all valid pure inputs $|\psi_b\rangle\in S_{\ell_b}$,
--
--   - *(completeness)* in the honest execution $\Pr[d_0=d_1=\mathsf{acc}]\ge1-\varepsilon(\kappa)$;
--   - *(valid-state preservation)* for each $b$ and every cut $t\in\{0,\dots,T\}$, when $P_{1-b}$ stops at cut $t$, the probability that $P_b$ accepts with an output failing $\mathsf{Ver}(\cdot,\ell_{1-b})$, or rejects with an output failing $\mathsf{Ver}(\cdot,\ell_b)$, is at most $\varepsilon(\kappa)$.
--
--   **Formalization Note.**
--   - *Valid-state preservation as an output test.* The paper asks that, with probability at least $1-\varepsilon_{\mathrm{val}}$, the output conditioned on the measurement outcomes is supported on the correct subspace. For any choice of the record conditioned on, this implies the bound above on the probability that the output fails its verification, which is the form the proof of Theorem 4.14 uses (the events $\mathsf{VerFail}_p$, p.28). The condition stated here is therefore the weaker one, and an impossibility result for it is the stronger statement.
--   - *Cuts.* A random cut is a mixture of fixed cuts, and a non-uniform adversary can have its cut hard-wired, so one negligible bound for all fixed cuts is the same as a negligible bound for every pre-determined fail-stop adversary.
--   - *Non-uniform qpt adversaries* are circuit families of polynomially bounded width and size, without a uniformity condition.
-- source:
--   Chung, Lee, Raizes, Thyagarajan, Quantum Fair Exchange, STOC 2027 submission (manuscript of 2026-11-02, sha256 0099b883…), Definition 4.13 (p.26), §4.3.2 (p.27, projective verification), Definition 4.3 (p.20)

import Mathlib
import Definitions.hex_8c.hex_95.Def_QFairEx_Computational

set_option autoImplicit false

noncomputable section

namespace QFairEx

open InvariantMoneySecurity.Decomposition

/-- The probability that two separate projective tests `{Pr, 1 − Pr}`, applied to the two halves
of a state `τ` on `n + n` qubits, both accept: `tr((Pr ⊗ Pr) τ)`. The two halves may be
entangled. -/
def bothAccept {n : ℕ} (Pr : Matrix (Bits n) (Bits n) ℂ)
    (τ : Matrix (Bits (n + n)) (Bits (n + n)) ℂ) : ℝ :=
  (∑ x : Bits n × Bits n, ∑ y : Bits n × Bits n, Pr x.1 y.1 * Pr x.2 y.2 * splitM τ y x).re

/-- **The syntax of a family of unclonable states with projective verification** (Chung, Lee,
Raizes, Thyagarajan, *Quantum Fair Exchange*, STOC 2027 submission (manuscript of 2026-11-02,
sha256 0099b883…), Definition 4.13, p.26, with the assumption of §4.3.2, p.27: "assume that
`Ver(·, ℓ)` implements the projective measurement `{Π_ℓ, I − Π_ℓ}` and returns the corresponding
post-measurement state").

At security parameter `κ` the states have `n κ` qubits and the labels `L κ` bits. The sampler
`Gen(1^κ)` returns the pure state `state κ j` and the label `label κ j` with probability
`prob κ j`, for `j` in a finite set of `N κ` outcomes (the values of the sampler's private
randomness). `proj κ ℓ` is the accepting projector `Π_ℓ`. -/
structure UnclonableScheme where
  n : ℕ → ℕ
  L : ℕ → ℕ
  N : ℕ → ℕ
  prob : ∀ κ, Fin (N κ) → ℝ
  state : ∀ κ, Fin (N κ) → Bits (n κ) → ℂ
  label : ∀ κ, Fin (N κ) → Bits (L κ)
  proj : ∀ κ, Bits (L κ) → Matrix (Bits (n κ)) (Bits (n κ)) ℂ

namespace UnclonableScheme

variable (U : UnclonableScheme)

/-- The probability `⟨ψ_j| Π_{ℓ_j} |ψ_j⟩` that the `j`-th sample passes its own verification. -/
def accProb (κ : ℕ) (j : Fin (U.N κ)) : ℝ :=
  born (U.proj κ (U.label κ j)) (pureDensity (U.state κ j))

/-- Well-formedness: `Gen` is a probability distribution over unit vectors with labels, and every
`Π_ℓ` is an orthogonal projector. -/
def WellFormed : Prop :=
  (∀ κ j, 0 ≤ U.prob κ j) ∧ (∀ κ, ∑ j, U.prob κ j = 1) ∧ (∀ κ j, IsUnitVec (U.state κ j)) ∧
  ∀ κ ℓ, (U.proj κ ℓ).conjTranspose = U.proj κ ℓ ∧ U.proj κ ℓ * U.proj κ ℓ = U.proj κ ℓ

/-- `Gen` and `Ver` are qpt algorithms (Definition 4.13: "A family of unclonable states consists
of qpt algorithms `(Gen, Ver)`"): a uniform circuit family without input outputs the label and
the state with the law of `Gen`, and a uniform circuit family maps a label and a state to the
decision (one wire, `acc` is `true`) and the post-measurement state of `{Π_ℓ, I − Π_ℓ}`. -/
def IsQPT : Prop :=
  (∃ G : QPT (fun _ => 0) (fun κ => U.L κ + U.n κ), ∀ κ,
    G.run κ (1 : Matrix (Bits 0) (Bits 0) ℂ) =
      ∑ j, (U.prob κ j : ℂ) • classicalQuantumInput (U.label κ j) (pureDensity (U.state κ j))) ∧
  ∃ V : QPT (fun κ => U.L κ + U.n κ) (fun κ => 1 + U.n κ), ∀ κ (ℓ : Bits (U.L κ))
      (ρ : Matrix (Bits (U.n κ)) (Bits (U.n κ)) ℂ),
    circBranch (V.circuit κ) ℓ (flagBits true) ρ = U.proj κ ℓ * ρ * U.proj κ ℓ ∧
    circBranch (V.circuit κ) ℓ (flagBits false) ρ = (1 - U.proj κ ℓ) * ρ * (1 - U.proj κ ℓ)

/-- **Correctness and nondisturbance** (Definition 4.13): for `(|ψ⟩, ℓ) ← Gen(1^κ)` and
`(v, σ) ← Ver(|ψ⟩⟨ψ|, ℓ)`, `Pr[v = acc] ≥ 1 − η(κ)` and `E⟨ψ|σ|ψ⟩ ≥ 1 − η(κ)` for a negligible
`η`. For the projective verification, with `a = ⟨ψ|Π_ℓ|ψ⟩`, the residual state has
`E_v ⟨ψ|σ|ψ⟩ = a² + (1 − a)²`. -/
def Correct : Prop :=
  ∃ η : ℕ → ℝ, Negligible η ∧ ∀ κ,
    1 - η κ ≤ ∑ j, U.prob κ j * U.accProb κ j ∧
    1 - η κ ≤ ∑ j, U.prob κ j * (U.accProb κ j ^ 2 + (1 - U.accProb κ j) ^ 2)

/-- **Unclonability** (Definition 4.13): every non-uniform qpt adversary, a family of circuits
of polynomially bounded width and size that receives `(1^κ, ℓ, |ψ⟩)` and returns two registers of
`n κ` qubits, makes both tests `Ver(·, ℓ)` accept with negligible probability. -/
def Unclonable : Prop :=
  ∀ A : (κ : ℕ) → Circuit (U.L κ + U.n κ) (U.n κ + U.n κ),
    (∃ q : Polynomial ℕ, ∀ κ, (A κ).width ≤ q.eval κ ∧ (A κ).gates.length ≤ q.eval κ) →
    ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ κ,
      ∑ j, U.prob κ j * bothAccept (U.proj κ (U.label κ j))
        ((A κ).run (classicalQuantumInput (U.label κ j) (pureDensity (U.state κ j)))) ≤ μ κ

/-- A family of unclonable states with projective verification (Definition 4.13). -/
def IsUnclonableFamily : Prop :=
  U.WellFormed ∧ U.IsQPT ∧ U.Correct ∧ U.Unclonable

end UnclonableScheme

/-- **Security against fail-stop adversaries** (Definition 4.3, p.20) of a protocol of the
computational setting, for the family of public verification pairs `(Ver(·, ℓ₀), Ver(·, ℓ₁))`
with labels `ℓ₀, ℓ₁` in the support of `Gen` (Theorem 4.14, p.27).

There is a negligible `ε` such that for every `κ`, all labels `ℓ₀, ℓ₁` in the support of
`Gen(1^κ)` and all valid pure inputs `|ψ_b⟩ ∈ S_{ℓ_b}`:
* *(completeness)* in the honest execution `Pr[d₀ = d₁ = acc] ≥ 1 − ε(κ)`;
* *(valid-state preservation)* for each `b`, every cut `t ∈ {0, …, T}` and the honest `P_b`
  against the fail-stop adversary controlling `P_{1−b}` with cut `t`: the probability that `P_b`
  accepts and its output fails the test `Ver(·, ℓ_{1−b})`, plus the probability that it rejects
  and its output fails `Ver(·, ℓ_b)`, is at most `ε(κ)`.

**Formalization Note.**
1. *Valid-state preservation as an output test.* The paper asks that with probability at least
   `1 − ε_val` the output, conditioned on the measurement outcomes, is supported on the correct
   subspace. Whatever the record conditioned on, this implies the bound stated here on the
   probability that the output fails the corresponding verification, which is the form used in
   the proof of Theorem 4.14 (the events `VerFail_p`, p.28). The hypothesis here is therefore the
   weaker one.
2. *Cuts.* A randomly sampled cut is a mixture of fixed cuts, and a non-uniform adversary can
   have its cut hard-wired (p.20), so one negligible `ε` for all fixed cuts is the same as a
   negligible bound for every pre-determined fail-stop adversary.
3. One function `ε` serves as `ε_cmp` and `ε_val`. -/
def FailStopSecure (U : UnclonableScheme) (F : CompProtocol U.n U.L) : Prop :=
  ∃ ε : ℕ → ℝ, Negligible ε ∧ ∀ (κ : ℕ) (j0 j1 : Fin (U.N κ)),
    0 < U.prob κ j0 → 0 < U.prob κ j1 →
    ∀ ψ0 ψ1 : Bits (U.n κ) → ℂ, IsUnitVec ψ0 → IsUnitVec ψ1 →
      (U.proj κ (U.label κ j0)).mulVec ψ0 = ψ0 → (U.proj κ (U.label κ j1)).mulVec ψ1 = ψ1 →
      1 - ε κ ≤ (F.protocol κ (U.label κ j0) (U.label κ j1)).honestAccAcc
        (pureDensity (prodVec ψ0 ψ1)) ∧
      ∀ t : ℕ, t ≤ F.T κ →
        born (1 - U.proj κ (U.label κ j1))
            ((F.protocol κ (U.label κ j0) (U.label κ j1)).stopAcc0
              (pureDensity (prodVec ψ0 ψ1)) t) +
          born (1 - U.proj κ (U.label κ j0))
            ((F.protocol κ (U.label κ j0) (U.label κ j1)).stopRej0
              (pureDensity (prodVec ψ0 ψ1)) t) ≤ ε κ ∧
        born (1 - U.proj κ (U.label κ j0))
            ((F.protocol κ (U.label κ j0) (U.label κ j1)).stopAcc1
              (pureDensity (prodVec ψ0 ψ1)) t) +
          born (1 - U.proj κ (U.label κ j1))
            ((F.protocol κ (U.label κ j0) (U.label κ j1)).stopRej1
              (pureDensity (prodVec ψ0 ψ1)) t) ≤ ε κ

end QFairEx


