-- Prove2me | Definitions.hex_95.hex_47.Def_FurrerMinMax_Operational
-- name    : FurrerMinMax_Operational
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:25.410615+00:00
-- url     : https://prove2.me/theorems/954773a4-5713-5fad-bbcf-be3975cc3b7b
-- title:
--   Fidelity, decoupling accuracy $d(\rho_{AB}|B)$, quantum channels, quantum correlation $q(\rho_{AB}|B)$, classical-quantum states and guessing probability
-- statement:
--   System $A=\ell^2(\alpha)$ is finite-dimensional, $d_A=|\alpha|$.
--
--   - Fidelity $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1$ (unsquared), $\tau_A=d_A^{-1}\mathrm{id}_A$.
--   - Decoupling accuracy (Definition 3): $d(\rho_{AB}|B)=\sup_{\sigma_B\in\mathcal S(H_B)}d_A\,F(\rho_{AB},\tau_A\otimes\sigma_B)^2\in[0,\infty]$.
--   - For a map $\mathcal E$ on operators of $H$ and a finite reference index set, $(\mathrm{id}\otimes\mathcal E)(X)$ applies $\mathcal E$ to each block $\langle r|X|s\rangle$ of $X$, so that $(\mathrm{id}\otimes\mathcal E)(|r\rangle\langle s|\otimes T)=|r\rangle\langle s|\otimes\mathcal E(T)$; with reference $A$ this is $(\mathcal I_A\otimes\mathcal E)\rho_{AB}$.
--   - $\mathcal E\in\mathrm{TPCPM}(H,H')$: $\mathcal E$ maps $\tau_1(H)$ to $\tau_1(H')$, is linear and trace preserving on $\tau_1(H)$, and is completely positive: $(\mathrm{id}_n\otimes\mathcal E)(X)\ge0$ for every $n$ and every positive trace-class $X$ on $\mathbb C^n\otimes H$.
--   - $|\Psi_{AB}\rangle=d_A^{-1/2}\sum_k|a_k\rangle|b_k\rangle$ (Eq. (27)) for an orthonormal basis $\{a_k\}$ of $H_A$ and an orthonormal system $\{b_k\}$ in $H_B$, and the quantum correlation (Definition 4) $q(\rho_{AB}|B)=\sup_{\mathcal E\in\mathrm{TPCPM}(H_B,H_B)}d_A\,F((\mathcal I_A\otimes\mathcal E)\rho_{AB},|\Psi_{AB}\rangle\langle\Psi_{AB}|)^2$.
--   - For a finite alphabet $X$, $P_X$ and operators $\rho_B^x$: $\rho_{XB}=\sum_xP_X(x)|x\rangle\langle x|\otimes\rho_B^x$ on $\ell^2(X)\otimes H_B$ (Eq. (31)); a POVM is a family $\{M_x\}_{x\in X}$ of positive bounded operators with $\sum_xM_x=\mathrm{id}_B$; the guessing probability is $g(\rho_{XB}|B)=\sup_{\{M_x\}}\sum_xP_X(x)\operatorname{tr}(\rho_B^xM_x)$ (Eq. (32)).
--
--   **Formalization Note** A channel is a function on all bounded operators of which only the values on trace-class operators are constrained and used. The quantum correlation is defined for each choice of $\{a_k\},\{b_k\}$; such a choice exists exactly when $\dim H_A\le\dim H_B$ (the standing assumption of Definition 4). Fidelities and suprema take values in $[0,\infty]$.
-- source:
--   F. Furrer, J. Åberg, R. Renner, Min- and Max-Entropy in Infinite Dimensions, arXiv:1004.1386v2, Definition 3, p. 6; TPCPM, p. 7; Eq. (27) and Definition 4, p. 8; Eqs. (31)-(32), p. 9

import Mathlib
import Definitions.hex_79.hex_04.Def_FurrerMinMax_Entropies

set_option autoImplicit false

open scoped ENNReal InnerProductSpace

/-!
# Fidelity, decoupling accuracy, channels, quantum correlation and guessing probability

Section IV of Furrer, Åberg, Renner, *Min- and Max-Entropy in Infinite Dimensions*,
arXiv:1004.1386v2: Definition 3 (p. 6), TPCPM (p. 7), Eq. (27) and Definition 4 (p. 8),
Eqs. (31)-(32) (p. 9). System `A = ℓ²(α)` is finite-dimensional (`[Fintype α]`, `d_A = card α`).

* `fidelity ρ σ = F(ρ, σ) = ‖√ρ √σ‖₁ ∈ [0, ∞]` (unsquared; finite for trace-class arguments).
* `maxMixed α = τ_A = d_A⁻¹ id_A`.
* `decoupling ρ = d(ρ_AB|B) = sup_{σ_B ∈ S(H_B)} d_A F(ρ_AB, τ_A ⊗ σ_B)²` (Eq. (24)).
* `block X r s`: the operator `⟨r|X|s⟩ ∈ L(H)` (the `(r, s)` block of `X` on `ℓ²(ρ × ι)`), and
  `ampl E X = (id ⊗ E)(X)`, the map `E` applied blockwise (`(id ⊗ E)(|r⟩⟨s| ⊗ T) = |r⟩⟨s| ⊗ E(T)`),
  for a finite reference index `ρ`. With reference `A` it is `(I_A ⊗ E)ρ_AB`.
* `IsTPCPM E`: `E : τ₁(H) → τ₁(H')` linear, trace preserving and completely positive
  (`id_n ⊗ E` positive for every `n`), p. 7. Only the values of `E` on trace-class operators enter.
* `maxEnt a b = |Ψ_AB⟩ = d_A^{−1/2} Σ_k |a_k⟩|b_k⟩` (Eq. (27)), `qCorr a b ρ = q(ρ_AB|B) =
  sup_E d_A F((I_A ⊗ E)ρ_AB, |Ψ_AB⟩⟨Ψ_AB|)²` over `E ∈ TPCPM(H_B, H_B)` (Eq. (28)).
* `cqState P ρx = ρ_XB = Σ_x P_X(x) |x⟩⟨x| ⊗ ρ_B^x` (Eq. (31)), `IsPOVM M` (positive operators
  summing to `id_B`), `guessProb P ρx = g(ρ_XB|B) = sup_{M} Σ_x P_X(x) tr(ρ_B^x M_x)` (Eq. (32)).
-/

noncomputable section

namespace FurrerMinMax

variable {α β χ : Type*}

/-- Fidelity `F(ρ, σ) = ‖√ρ √σ‖₁` (p. 6). -/
def fidelity {ι : Type*} (ρ σ : Op ι) : ℝ≥0∞ := traceNorm (sqrtOp ρ * sqrtOp σ)

/-- The maximally mixed state `τ_A = d_A⁻¹ id_A` on a finite-dimensional `ℓ²(α)`. -/
def maxMixed (α : Type*) [Fintype α] : Op α := ((Fintype.card α : ℂ)⁻¹) • (1 : Op α)

/-- Decoupling accuracy `d(ρ_AB|B) = sup_{σ_B ∈ S(H_B)} d_A F(ρ_AB, τ_A ⊗ σ_B)²` (Definition 3). -/
def decoupling [Fintype α] (ρ : Op (α × β)) : ℝ≥0∞ :=
  ⨆ (σ : Op β) (_ : IsState σ),
    (Fintype.card α : ℝ≥0∞) * fidelity ρ (kron (maxMixed α) σ) ^ 2

/-- The block `⟨r|X|s⟩` of an operator `X` on `ℓ²(ρ × ι)`, an operator on `ℓ²(ι)`. -/
def block {ρ ι : Type*} (X : Op (ρ × ι)) (r s : ρ) : Op ι :=
  ofEntries fun i j => entry X (r, i) (s, j)

/-- `(id ⊗ E)(X)`: the map `E` applied to each block of `X` (finite reference index `ρ`). -/
def ampl {ρ ι κ : Type*} (E : Op ι → Op κ) (X : Op (ρ × ι)) : Op (ρ × κ) :=
  ofEntries fun p q => entry (E (block X p.1 q.1)) p.2 q.2

/-- `E ∈ TPCPM(H, H')`: a linear, trace-preserving, completely positive map `τ₁(H) → τ₁(H')`. -/
def IsTPCPM {ι κ : Type*} (E : Op ι → Op κ) : Prop :=
  (∀ T, IsTraceClass T → IsTraceClass (E T)) ∧
  (∀ S T, IsTraceClass S → IsTraceClass T → E (S + T) = E S + E T) ∧
  (∀ (c : ℂ) T, IsTraceClass T → E (c • T) = c • E T) ∧
  (∀ T, IsTraceClass T → tr (E T) = tr T) ∧
  (∀ (n : ℕ) (X : Op (Fin n × ι)), IsPosTC X → 0 ≤ ampl E X)

/-- `|Ψ_AB⟩ = d_A^{−1/2} Σ_k |a_k⟩|b_k⟩` (Eq. (27)). -/
def maxEnt [Fintype α] (a : α → Hil α) (b : α → Hil β) : Hil (α × β) :=
  ((Real.sqrt (Fintype.card α) : ℂ)⁻¹) • ∑ k, tensorVec (a k) (b k)

/-- Quantum correlation `q(ρ_AB|B) = sup_E d_A F((I_A ⊗ E)ρ_AB, |Ψ_AB⟩⟨Ψ_AB|)²` over
`E ∈ TPCPM(H_B, H_B)` (Definition 4, Eq. (28)). -/
def qCorr [Fintype α] (a : α → Hil α) (b : α → Hil β) (ρ : Op (α × β)) : ℝ≥0∞ :=
  ⨆ (E : Op β → Op β) (_ : IsTPCPM E),
    (Fintype.card α : ℝ≥0∞) * fidelity (ampl E ρ) (ketbra (maxEnt a b)) ^ 2

/-- Classical-quantum state `ρ_XB = Σ_x P_X(x) |x⟩⟨x| ⊗ ρ_B^x` (Eq. (31)). -/
def cqState [Fintype χ] (P : χ → ℝ) (ρx : χ → Op β) : Op (χ × β) :=
  ∑ x, ((P x : ℝ) : ℂ) • kron (ketbra (ket x)) (ρx x)

/-- `{M_x}_{x ∈ X}` is a POVM on `H_B`: positive bounded operators summing to `id_B`. -/
def IsPOVM [Fintype χ] (M : χ → Op β) : Prop := (∀ x, 0 ≤ M x) ∧ ∑ x, M x = 1

/-- Guessing probability `g(ρ_XB|B) = sup_{M POVM} Σ_x P_X(x) tr(ρ_B^x M_x)` (Eq. (32)). -/
def guessProb [Fintype χ] (P : χ → ℝ) (ρx : χ → Op β) : ℝ≥0∞ :=
  ⨆ (M : χ → Op β) (_ : IsPOVM M), ENNReal.ofReal (∑ x, P x * (tr (ρx x * M x)).re)

end FurrerMinMax


