-- Prove2me | Definitions.hex_c8.hex_8f.Def_QFTLocalOps_Bell
-- name    : QFTLocalOps_Bell
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:51.231678+00:00
-- url     : https://prove2.me/theorems/c88f23dd-0082-57af-8486-db4d782c9406
-- title:
--   Bell scenarios and the correlation sets $C_{ns}$, $C_{qa}$, $C_{qc}$; box norm
-- statement:
--   In the Bell scenario $(M,N)$ a **behavior** is $P(a,b|\alpha,\beta)$, $a,b<M$, $\alpha,\beta<N$, a probability distribution of $(a,b)$ for each $(\alpha,\beta)$.
--
--   1. $C_{ns}$: behaviors whose marginals $\sum_aP(a,b|\alpha,\beta)$, $\sum_bP(a,b|\alpha,\beta)$ do not depend on $\alpha$, resp. $\beta$ (28).
--   2. $C_{qa}$: the closure of the quantum behaviors $P(a,b|\alpha,\beta)=\langle\psi|M^A_{a|\alpha}\otimes M^B_{b|\beta}|\psi\rangle$ (29).
--   3. $C_{qc}$: behaviors $\langle\psi|M^A_{a|\alpha}M^B_{b|\beta}|\psi\rangle$ with commuting POVMs on one Hilbert space (30).
--
--   The **box norm** is $\|Q\|=\max_{\alpha,\beta}\sum_{a,b}|Q(a,b|\alpha,\beta)|$ (34) and $P^I\equiv1/M^2$ is the maximally mixed box (157).
--
--   **Formalization Note** The quantum set inside the closure uses finite-dimensional tensor-product representations; its closure coincides with the closure of the set of quantum behaviors with arbitrary Hilbert spaces (finite-dimensional truncation), so `Cqa` is the paper's $C_{qa}$.
-- source:
--   J. Mandrysch, R. Simmons, M. Navascués, Causality and realizability of local operations in quantum field theory, arXiv:2607.12976v2, pp. 10-12, 36, Section II G, eqs. (27)-(30), (34), (157)

import Mathlib

open scoped Matrix Kronecker ComplexOrder

namespace QFTLocalOps

/-! # Bell scenarios and correlation sets (arXiv:2607.12976v2, Section II G, pp. 10-12)

In the Bell scenario `(M, N)` Alice and Bob choose inputs `α, β ∈ {0, …, N-1}` and obtain outcomes
`a, b ∈ {0, …, M-1}`. A behavior is the vector `P(a, b | α, β)` (eq. (27)), here a function
`Fin M → Fin M → Fin N → Fin N → ℝ` evaluated as `P a b α β`. -/

/-- Behaviors (correlations, boxes) in the Bell scenario `(M, N)`: `P a b α β = P(a, b|α, β)`. -/
abbrev Behavior (M N : ℕ) : Type := Fin M → Fin M → Fin N → Fin N → ℝ

variable {M N : ℕ}

/-- `P` is a probability distribution of `(a, b)` for every pair of inputs `(α, β)`. -/
def IsProbBehavior (P : Behavior M N) : Prop :=
  (∀ a b α β, 0 ≤ P a b α β) ∧ ∀ α β, ∑ a, ∑ b, P a b α β = 1

/-- The non-signalling set `C_ns` (eq. (28)): behaviors whose marginals `Σ_a P(a,b|α,β)` do not
depend on `α` and `Σ_b P(a,b|α,β)` do not depend on `β`. -/
def Cns (M N : ℕ) : Set (Behavior M N) :=
  {P | IsProbBehavior P ∧
    (∀ b β α α', ∑ a, P a b α β = ∑ a, P a b α' β) ∧
    (∀ a α β β', ∑ b, P a b α β = ∑ b, P a b α β')}

/-- Quantum behaviors with finite-dimensional tensor-product representations
(eq. (29) with `H_A = ℂ^{dA}`, `H_B = ℂ^{dB}`): a unit vector `ψ ∈ ℂ^{dA} ⊗ ℂ^{dB}` and POVMs
`{M^A_{a|α}}_a`, `{M^B_{b|β}}_b` with `P(a,b|α,β) = ⟨ψ| M^A_{a|α} ⊗ M^B_{b|β} |ψ⟩`. -/
def Cq (M N : ℕ) : Set (Behavior M N) :=
  {P | ∃ (dA dB : ℕ) (ψ : Fin dA × Fin dB → ℂ)
      (MA : Fin N → Fin M → Matrix (Fin dA) (Fin dA) ℂ)
      (MB : Fin N → Fin M → Matrix (Fin dB) (Fin dB) ℂ),
      star ψ ⬝ᵥ ψ = 1 ∧
      (∀ α a, (MA α a).PosSemidef) ∧ (∀ β b, (MB β b).PosSemidef) ∧
      (∀ α, ∑ a, MA α a = 1) ∧ (∀ β, ∑ b, MB β b = 1) ∧
      ∀ a b α β, ((P a b α β : ℝ) : ℂ) = star ψ ⬝ᵥ ((MA α a ⊗ₖ MB β b) *ᵥ ψ)}

/-- The set `C_qa`: the closure of the set of quantum behaviors (p. 11). -/
def Cqa (M N : ℕ) : Set (Behavior M N) := closure (Cq M N)

/-- The commuting-operator set `C_qc` (eq. (30)): a Hilbert space `H_AB`, a unit vector `ψ` and
POVMs `{M^A_{a|α}}`, `{M^B_{b|β}}` on `H_AB` with `[M^A_{a|α}, M^B_{b|β}] = 0` and
`P(a,b|α,β) = ⟨ψ| M^A_{a|α} M^B_{b|β} |ψ⟩`. -/
def Cqc (M N : ℕ) : Set (Behavior M N) :=
  {P | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ψ : H) (MA : Fin N → Fin M → H →L[ℂ] H) (MB : Fin N → Fin M → H →L[ℂ] H),
      ‖ψ‖ = 1 ∧
      (∀ α a, (MA α a).IsPositive) ∧ (∀ β b, (MB β b).IsPositive) ∧
      (∀ α, ∑ a, MA α a = 1) ∧ (∀ β, ∑ b, MB β b = 1) ∧
      (∀ α a β b, MA α a * MB β b = MB β b * MA α a) ∧
      ∀ a b α β, ((P a b α β : ℝ) : ℂ) = inner ℂ ψ ((MA α a * MB β b) ψ)}

/-- The box norm (eq. (34)): `‖Q‖ = max_{α,β} Σ_{a,b} |Q(a,b|α,β)|`. -/
noncomputable def boxNorm (Q : Behavior M N) : ℝ :=
  ⨆ (α : Fin N) (β : Fin N), ∑ a, ∑ b, |Q a b α β|

/-- The maximally mixed box `P^I(a,b|α,β) = 1/M²` (eq. (157)). -/
noncomputable def mixedBox (M N : ℕ) : Behavior M N := fun _ _ _ _ => 1 / (M : ℝ) ^ 2

end QFTLocalOps


