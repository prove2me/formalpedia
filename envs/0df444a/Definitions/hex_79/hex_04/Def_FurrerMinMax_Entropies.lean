-- Prove2me | Definitions.hex_79.hex_04.Def_FurrerMinMax_Entropies
-- name    : FurrerMinMax_Entropies
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:05:30.554423+00:00
-- url     : https://prove2.me/theorems/7904f5a0-5ab4-5b19-9a6c-db72d08721a2
-- title:
--   Conditional min- and max-entropy $H_{\min}(\rho_{AB}|\sigma_B)$, $H_{\min}(\rho_{AB}|B)$, $H_{\max}(\rho_{AB}|B)$, $\Lambda$, and generators of projected states
-- statement:
--   Let $H_A=\ell^2(\alpha)$, $H_B=\ell^2(\beta)$ and $\rho_{AB}$ an operator on $H_A\otimes H_B$; "log" is binary.
--
--   - $\Lambda(\rho_{AB}|\sigma_B)=\inf\{\lambda\in\mathbb R\mid\lambda\,\mathrm{id}_A\otimes\sigma_B\ge\rho_{AB}\}\in[0,\infty]$ (Eq. (5); $\inf\emptyset=+\infty$), and $H_{\min}(\rho_{AB}|\sigma_B)=-\log\Lambda(\rho_{AB}|\sigma_B)\in[-\infty,+\infty]$ (Definition 1, Eq. (1)).
--   - $H_{\min}(\rho_{AB}|B)=\sup_{\sigma_B\in\mathcal S(H_B)}H_{\min}(\rho_{AB}|\sigma_B)$ (Eq. (2)).
--   - $\Lambda(\rho_{AB}|B)=\inf\{\operatorname{tr}\tilde\sigma_B\mid\tilde\sigma_B\in\tau_1^+(H_B),\ \mathrm{id}_A\otimes\tilde\sigma_B\ge\rho_{AB}\}$ (Eq. (6)), and $\Lambda(\rho_{AB}|U_B)$, the same infimum over $\tilde\sigma_B\in\tau_1^+(U_B)$ for the range $U_B$ of a projector $P$ (operators $\tilde\sigma$ on $H_B$ with $P\tilde\sigma P=\tilde\sigma$; Lemma 8).
--   - $H_{\min}(\rho_{AB}|B_k)$: the min-entropy (2) with $B$ restricted to $U_B=\operatorname{ran}P$, i.e. the supremum over states $\sigma$ of $H_B$ with $P\sigma P=\sigma$.
--   - A purification of $\rho_{AB}$ is $\psi\in H_A\otimes H_B\otimes H_C$ with $\operatorname{tr}_C|\psi\rangle\langle\psi|=\rho_{AB}$; $\rho_{AC}=\operatorname{tr}_B|\psi\rangle\langle\psi|$.
--   - $H_{\max}(\rho_{AB}|B)=-H_{\min}(\rho_{AC}|C)$ (Eq. (3)), taken as the supremum over all purifications into the ancilla $H_C=\ell^2(\alpha\times\beta)$.
--   - A generator of projected states (Definition 2) is a pair of sequences of orthogonal projectors $P_k^A$, $P_k^B$ with finite-dimensional ranges $U_k^A,U_k^B$, $P_k\le P_{k'}$ for $k\le k'$, converging to the identity in the weak operator topology as $k\to\infty$. The projected states are $\rho^k_{AB}=(P_k^A\otimes P_k^B)\rho_{AB}(P_k^A\otimes P_k^B)$ (Eq. (7)) and the normalized projected states $\hat\rho^k_{AB}=\rho^k_{AB}/\operatorname{tr}\rho^k_{AB}$ (Eq. (8)).
--
--   **Formalization Note** $\Lambda$ is computed in $[0,\infty]$ (the infimum of $\max(\lambda,0)$), which agrees with Eq. (5) except when $\rho=\sigma=0$, where the real infimum is $-\infty$ and the source's $-\log$ is undefined; there $\Lambda=0$, $H_{\min}=+\infty$. $H_{\max}$ does not depend on the purification (p. 3); the fixed ancilla $\ell^2(\alpha\times\beta)$ holds a purification $\sum_j\sqrt{p_j}|e_j\rangle|e_j\rangle$ of every $\rho\in\tau_1^+(H_A\otimes H_B)$, so the supremum is the paper's value. $\rho/\operatorname{tr}\rho$ uses $0^{-1}=0$ when $\operatorname{tr}\rho=0$; it is used only for large $k$. The page's "$\lim_{k\to0}$" in the definition of operator convergence (p. 3) is read as $k\to\infty$.
-- source:
--   F. Furrer, J. Åberg, R. Renner, Min- and Max-Entropy in Infinite Dimensions, arXiv:1004.1386v2, Definition 1 and Eqs. (1)-(6), p. 3; Definition 2 and Eqs. (7)-(8), pp. 3-4; Lemma 8, p. 13

import Mathlib
import Definitions.hex_ab.hex_a1.Def_FurrerMinMax_Operators

set_option autoImplicit false

open scoped ENNReal InnerProductSpace

/-!
# Conditional min- and max-entropy; generators of projected states

Definitions 1 and 2 of Furrer, Åberg, Renner, *Min- and Max-Entropy in Infinite Dimensions*,
arXiv:1004.1386v2, pp. 3-4, and the quantities of Eqs. (4)-(6) and Lemma 8 (p. 13).
A bipartite system is `ℓ²(α × β)` (`A = ℓ²(α)`, conditioning system `B = ℓ²(β)`); `log` is binary.

* `Lam ρ σ = Λ(ρ_AB|σ_B) = inf{λ ∈ ℝ | λ id_A ⊗ σ_B ≥ ρ_AB} ∈ [0, ∞]` (Eq. (5)); `inf ∅ = +∞`.
  It is computed in `[0, ∞]` (`λ ↦ max(λ, 0)`), which changes nothing when `ρ ≠ 0` and gives `0`
  in the degenerate case `ρ = σ = 0`, where the real infimum is `−∞` and `−log` is undefined.
* `HminCond ρ σ = H_min(ρ_AB|σ_B) = −log Λ(ρ_AB|σ_B) ∈ [−∞, +∞]` (Eq. (1)): `−∞` when no `λ`
  works, `+∞` when `Λ = 0`.
* `HminB ρ = H_min(ρ_AB|B) = sup_{σ_B ∈ S(H_B)} H_min(ρ_AB|σ_B)` (Eq. (2)).
* `LamB ρ = Λ(ρ_AB|B) = inf{tr σ̃_B | σ̃_B ∈ τ₁⁺(H_B), id_A ⊗ σ̃_B ≥ ρ_AB}` (Eq. (6)).
* `LamSub P ρ = Λ(ρ_AB|U_B)`: the infimum (6) over `σ̃ ∈ τ₁⁺(U_B)`, `U_B` the range of the
  projector `P` (Lemma 8 (ii)); an operator on `U_B` is an operator `σ̃` on `H_B` with
  `P σ̃ P = σ̃`.
* `HminSub P ρ = H_min(ρ_AB|B_k)`: the min-entropy (2) with `B` restricted to `U_B = ran P`, the
  supremum over states `σ` on `U_B` (states `σ ∈ S(H_B)` with `P σ P = σ`) (Proposition 1, p. 4).
* `IsPurification ψ ρ`: `ψ ∈ H_A ⊗ H_B ⊗ H_C` with `tr_C |ψ⟩⟨ψ| = ρ_AB`.
* `margAC X = tr_B X` for an operator `X` on `ℓ²((α × β) × γ)`, an operator on `ℓ²(α × γ)`.
* `Hmax ρ = H_max(ρ_AB|B) = −H_min(ρ_AC|C)` (Eq. (3)), `ρ_AC = tr_B |ψ⟩⟨ψ|` for a purification
  `ψ` of `ρ_AB`. The value does not depend on the purification (p. 3); it is taken as the supremum
  over all purifications into the fixed separable ancilla `H_C = ℓ²(α × β)`, which holds a
  purification of every `ρ ∈ τ₁⁺(H_A ⊗ H_B)` (`ψ = Σ_j √p_j |e_j⟩|e_j⟩` from an eigen-decomposition).
* `IsGenerator PA PB` (Definition 2): projectors `P_k^A`, `P_k^B` with finite-dimensional ranges
  `U_k^A`, `U_k^B`, nondecreasing in `k` (Loewner order), converging to the identity in the weak
  operator topology as `k → ∞`.
* `projState PA PB ρ k = ρ^k = (P_k^A ⊗ P_k^B) ρ (P_k^A ⊗ P_k^B)` (Eq. (7)), `normalize T =
  T / tr T` (Eq. (8); only used where `tr T ≠ 0`, i.e. for all large `k`).
-/

noncomputable section

namespace FurrerMinMax

variable {α β γ : Type*}

/-- `Λ(ρ_AB|σ_B) = inf{λ ∈ ℝ | λ id_A ⊗ σ_B ≥ ρ_AB} ∈ [0, ∞]` (Eq. (5)). -/
def Lam (ρ : Op (α × β)) (σ : Op β) : ℝ≥0∞ :=
  sInf {x : ℝ≥0∞ | ∃ l : ℝ, x = ENNReal.ofReal l ∧ ρ ≤ (l : ℂ) • kron (1 : Op α) σ}

/-- `H_min(ρ_AB|σ_B) = −log Λ(ρ_AB|σ_B) ∈ [−∞, +∞]` (Definition 1, Eq. (1)). -/
def HminCond (ρ : Op (α × β)) (σ : Op β) : EReal := -log2 (Lam ρ σ)

/-- `H_min(ρ_AB|B) = sup_{σ_B ∈ S(H_B)} H_min(ρ_AB|σ_B)` (Definition 1, Eq. (2)). -/
def HminB (ρ : Op (α × β)) : EReal := ⨆ (σ : Op β) (_ : IsState σ), HminCond ρ σ

/-- `Λ(ρ_AB|B) = inf{tr σ̃_B | σ̃_B ∈ τ₁⁺(H_B), id_A ⊗ σ̃_B ≥ ρ_AB} ∈ [0, ∞]` (Eq. (6)). -/
def LamB (ρ : Op (α × β)) : ℝ≥0∞ :=
  sInf {x : ℝ≥0∞ | ∃ σ : Op β, IsPosTC σ ∧ ρ ≤ kron (1 : Op α) σ ∧ x = trPos σ}

/-- `Λ(ρ_AB|U_B)`: the infimum (6) over `σ̃ ∈ τ₁⁺(U_B)`, `U_B = ran P` (Lemma 8 (ii)). -/
def LamSub (P : Op β) (ρ : Op (α × β)) : ℝ≥0∞ :=
  sInf {x : ℝ≥0∞ | ∃ σ : Op β, IsPosTC σ ∧ P * σ * P = σ ∧ ρ ≤ kron (1 : Op α) σ ∧
    x = trPos σ}

/-- `H_min(ρ_AB|B_k)`: the min-entropy (2) with system `B` restricted to `U_B = ran P`
(supremum over the states on `U_B`, i.e. states `σ` of `H_B` with `P σ P = σ`). -/
def HminSub (P : Op β) (ρ : Op (α × β)) : EReal :=
  ⨆ (σ : Op β) (_ : IsState σ ∧ P * σ * P = σ), HminCond ρ σ

/-- `ψ ∈ H_A ⊗ H_B ⊗ H_C` purifies `ρ_AB`: `tr_C |ψ⟩⟨ψ| = ρ_AB`. -/
def IsPurification (ψ : Hil ((α × β) × γ)) (ρ : Op (α × β)) : Prop := ptrR (ketbra ψ) = ρ

/-- `tr_B X` for `X` on `H_A ⊗ H_B ⊗ H_C = ℓ²((α × β) × γ)`, an operator on `ℓ²(α × γ)`. -/
def margAC (X : Op ((α × β) × γ)) : Op (α × γ) :=
  ofEntries fun p q => ∑' b : β, entry X ((p.1, b), p.2) ((q.1, b), q.2)

/-- `H_max(ρ_AB|B) = −H_min(ρ_AC|C)` for a purification `ρ_ABC = |ψ⟩⟨ψ|` of `ρ_AB` (Eq. (3)),
over the ancilla `H_C = ℓ²(α × β)`; the value is the same for every purification (p. 3). -/
def Hmax (ρ : Op (α × β)) : EReal :=
  ⨆ (ψ : Hil ((α × β) × (α × β))) (_ : IsPurification ψ ρ), -HminB (margAC (ketbra ψ))

/-- A generator of projected states (Definition 2, p. 3). -/
structure IsGenerator (PA : ℕ → Op α) (PB : ℕ → Op β) : Prop where
  projA : ∀ k, IsStarProjection (PA k)
  projB : ∀ k, IsStarProjection (PB k)
  finA : ∀ k, FiniteDimensional ℂ (LinearMap.range (PA k : Hil α →ₗ[ℂ] Hil α))
  finB : ∀ k, FiniteDimensional ℂ (LinearMap.range (PB k : Hil β →ₗ[ℂ] Hil β))
  monoA : Monotone PA
  monoB : Monotone PB
  wotA : WOTTendsto PA 1
  wotB : WOTTendsto PB 1

/-- Projected state `ρ^k = (P_k^A ⊗ P_k^B) ρ (P_k^A ⊗ P_k^B)` (Eq. (7)). -/
def projState (PA : ℕ → Op α) (PB : ℕ → Op β) (ρ : Op (α × β)) (k : ℕ) : Op (α × β) :=
  kron (PA k) (PB k) * ρ * kron (PA k) (PB k)

/-- `T / tr T` (Eq. (8)); used only where `tr T ≠ 0`. -/
def normalize {ι : Type*} (T : Op ι) : Op ι := (tr T)⁻¹ • T

end FurrerMinMax


