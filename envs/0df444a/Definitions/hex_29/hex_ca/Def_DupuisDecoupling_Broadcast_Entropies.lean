-- Prove2me | Definitions.hex_29.hex_ca.Def_DupuisDecoupling_Broadcast_Entropies
-- name    : DupuisDecoupling_Broadcast_Entropies
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T12:51:28.258225+00:00
-- url     : https://prove2.me/theorems/29cae0d0-6057-576b-ad35-992197cde6af
-- title:
--   Entropies in bits: H(A|B), I(A;B), I(A⟩B), H_min, H_max and their ε-smoothings over the fidelity-distance ball (Defs 2.4–2.15)
-- statement:
--   Logarithms are base 2. For a state $\rho^{AB}$ on finite-dimensional systems: $H(A|B)_\rho=H(AB)_\rho-H(B)_\rho$ (Def. 2.5), $I(A;B)_\rho=H(A)_\rho+H(B)_\rho-H(AB)_\rho$ (Def. 2.6), $I(A\rangle B)_\rho=-H(A|B)_\rho$ (Def. 2.8), with $H$ the von Neumann entropy in bits.
--
--   For $\rho^{AB}\in\mathrm{Pos}(A\otimes B)$: $H_{\min}(A|B)_\rho=-\log\min\{\operatorname{Tr}\sigma^B:\sigma^B\in\mathrm{Pos}(B),\ \rho^{AB}\le\mathbb 1^A\otimes\sigma^B\}$ (Def. 2.10), valued in $[-\infty,+\infty]$ with $-\log0=+\infty$; $H_{\max}(A|B)_\rho=-H_{\min}(A|C)_\psi$ for a purification $\psi^{ABC}$ (Def. 2.12), here the canonical purification $|\psi\rangle=\sum_x\sqrt\rho|x\rangle^{AB}\otimes|x\rangle^{C}$, $C\cong A\otimes B$.
--
--   The fidelity is $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1$ (Def. 2.1), the fidelity distance $d_F(\rho,\sigma)=\sqrt{1-F(\rho,\sigma)^2}$ (Def. 2.2), and the smoothing ball is $\mathfrak B(\rho,\varepsilon)=\{\tilde\rho\ge0:\operatorname{Tr}\tilde\rho\le1,\ d_F(\rho,\tilde\rho)\le\varepsilon\}$ (p. 19). The smooth entropies are $H^\varepsilon_{\min}(A|B)_\rho=\max_{\tilde\rho\in\mathfrak B(\rho,\varepsilon)}H_{\min}(A|B)_{\tilde\rho}$ and $H^\varepsilon_{\max}(A|B)_\rho=\min_{\tilde\rho\in\mathfrak B(\rho,\varepsilon)}H_{\max}(A|B)_{\tilde\rho}$ (Defs. 2.13, 2.15), written as supremum and infimum in the extended reals. Unconditional entropies $H(A)$ are the conditional ones with a trivial (one-dimensional) conditioning system.
--
--   **Formalization Note** `margVec join τ` is the reduced state of a pure vector $\tau$ on the systems listed by `join`. The minimum in Def. 2.10 is the infimum of a nonempty set bounded below by 0 (attained). The thesis states the value of $H_{\max}$ is independent of the purification; the canonical one is used. `half x` is $\tfrac12x$ in the extended reals.
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Definitions 2.1, 2.2, 2.4–2.8, 2.10, 2.12, 2.13, 2.15 and the smoothing ball, pp. 12–19

import Mathlib
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_d7.hex_72.Def_QAlgorithms_Defs_QuantumInformation
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_e4.hex_96.Def_DupuisDecoupling_Coding_Entropy

/-!
# Entropies of Dupuis, *The decoupling approach to quantum information theory*, Chapter 2,
as used in Chapter 5 (arXiv:1004.1641v1)

Logarithms are base 2 (Notation, p. ix). Von Neumann entropies are the published
`QAlgorithms.vnEntropy` (bits). The one-shot entropies are defined on `Pos(A ⊗ B)` as in
Definitions 2.10 and 2.12 and are `EReal`-valued: `H_min(A|B)_0 = +∞`, `H_max(A|B)_0 = −∞`.
-/

noncomputable section

open scoped Matrix ComplexConjugate ENNReal ComplexOrder Kronecker

namespace DupuisDecoupling.Broadcast

open QAlgorithms

/-- The reduced state on `J` of the pure state `|τ⟩⟨τ|` on `I`, tracing out `K`, where
`join : J → K → I` lists the coordinates of `I` as a pair `(j, k)` (every use below is a
bijection `J × K ≃ I` that only regroups tensor factors):
`(Tr_K |τ⟩⟨τ|)_{j j'} = Σ_k τ(join j k) conj(τ(join j' k))`. -/
def margVec {I J K : Type} [Fintype K] (join : J → K → I) (τ : EuclideanSpace ℂ I) :
    Matrix J J ℂ :=
  Matrix.of fun j j' => ∑ k, τ (join j k) * conj (τ (join j' k))

/-- Quantum mutual information, Definition 2.6, p. 14:
`I(A;B)_ρ = H(A)_ρ + H(B)_ρ − H(AB)_ρ`. -/
def mutualInfo {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  vnEntropy (traceRight ρ) + vnEntropy (traceLeft ρ) - vnEntropy ρ

/-- The set `{Tr σ^B : σ^B ∈ Pos(B), ρ^{AB} ≤ 𝟙^A ⊗ σ^B}` of Definition 2.10, p. 17. -/
def minEntropySet {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : Set ℝ :=
  {t | ∃ σ : Matrix B B ℂ, σ.PosSemidef ∧ ((1 : Matrix A A ℂ) ⊗ₖ σ - ρ).PosSemidef ∧
    t = σ.trace.re}

/-- Conditional min-entropy, Definition 2.10, p. 17: for `ρ^{AB} ∈ Pos(A ⊗ B)`,
`H_min(A|B)_ρ = −log min{Tr σ^B : σ^B ∈ Pos(B), ρ^{AB} ≤ 𝟙^A ⊗ σ^B}`, in `EReal`, with
`−log 0 = +∞` (the minimum is `0` exactly when `ρ = 0`). The set is nonempty and bounded
below by `0`, so the real `sInf` is its minimum. -/
def hmin {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  if sInf (minEntropySet ρ) ≤ 0 then ⊤ else ((-Real.logb 2 (sInf (minEntropySet ρ)) : ℝ) : EReal)

/-- The reduced state on `A ⊗ C` of the canonical purification
`|ψ⟩^{ABC} = Σ_x √ρ |x⟩^{AB} ⊗ |x⟩^C` of `ρ^{AB}`, with `C ≅ A ⊗ B`:
`ψ^{AC}_{(a,c),(a',c')} = Σ_b (√ρ)_{(a,b),c} conj((√ρ)_{(a',b),c'})`. -/
def purifAC {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : Matrix (A × (A × B)) (A × (A × B)) ℂ :=
  Matrix.of fun p q => ∑ b : B,
    cfc Real.sqrt ρ (p.1, b) p.2 * conj (cfc Real.sqrt ρ (q.1, b) q.2)

/-- Conditional max-entropy, Definition 2.12, p. 18: `H_max(A|B)_ψ = −H_min(A|C)_ψ` for a
purification `ψ^{ABC}`; here `ψ` is the canonical purification of `ρ^{AB}` (the thesis notes
the value does not depend on the purification). -/
def hmax {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  -hmin (purifAC ρ)

/-- Fidelity distance, Definitions 2.1–2.2, p. 12: `d_F(ρ, σ) = √(1 − F(ρ, σ)²)` with the
root fidelity `F(ρ, σ) = ‖√ρ √σ‖₁ = Tr √(√ρ σ √ρ)` (published `QAlgorithms.rootFidelity`). -/
def fidelityDist {ι : Type} [Fintype ι] [DecidableEq ι] (ρ σ : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (1 - rootFidelity ρ σ ^ 2)

/-- Smoothing ball, p. 19: `𝔅(ρ, ε) = {ρ̃ : Tr ρ̃ ≤ 1, d_F(ρ, ρ̃) ≤ ε}`, `ρ̃` positive
semidefinite (subnormalized states). -/
def smoothBall {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (ε : ℝ) :
    Set (Matrix ι ι ℂ) :=
  {ρ' | ρ'.PosSemidef ∧ ρ'.trace.re ≤ 1 ∧ fidelityDist ρ ρ' ≤ ε}

/-- Smooth conditional min-entropy, Definition 2.13, p. 19:
`H^ε_min(A|B)_ρ = max_{σ ∈ 𝔅(ρ, ε)} H_min(A|B)_σ` (supremum in `EReal`). -/
def smoothHmin {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ε : ℝ) (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  sSup (hmin '' smoothBall ρ ε)

/-- Smooth conditional max-entropy, Definition 2.15, p. 19:
`H^ε_max(A|B)_ρ = min_{σ ∈ 𝔅(ρ, ε)} H_max(A|B)_σ` (infimum in `EReal`). -/
def smoothHmax {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ε : ℝ) (ρ : Matrix (A × B) (A × B) ℂ) : EReal :=
  sInf (hmax '' smoothBall ρ ε)

/-- An operator on `A` viewed on `A ⊗ ℂ` (trivial conditioning system), so that the
unconditional entropies are `H(A) = H(A|∅)`. -/
def onUnit {A : Type} (ρ : Matrix A A ℂ) : Matrix (A × Unit) (A × Unit) ℂ :=
  Matrix.of fun p q => ρ p.1 q.1

/-- `½ x` for an extended real `x`. -/
def half (x : EReal) : EReal := ((1 / 2 : ℝ) : EReal) * x

end DupuisDecoupling.Broadcast

end


