-- Prove2me | Definitions.hex_86.hex_8b.Def_ConstructiveMOE_Entropy
-- name    : ConstructiveMOE_Entropy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:08.701992+00:00
-- url     : https://prove2.me/theorems/868bb267-616c-5835-aa38-68b0b1529d50
-- title:
--   Density matrices, von Neumann and Rényi-$p$ entropies ($p\in[0,\infty]$), $H_{\min}$ and $H_{p,\min}$, operator, Hilbert–Schmidt and Euclidean norms
-- statement:
--   All logarithms are natural. A density matrix $\rho$ is positive semidefinite with $\operatorname{Tr}\rho=1$. For a matrix $\sigma$ with eigenvalues $\lambda_i$ (with multiplicity),
--   $$H(\sigma)=-\operatorname{Tr}(\sigma\log\sigma)=-\sum_i\lambda_i\log\lambda_i\quad(0\log0=0),$$
--   $$H_p(\sigma)=\frac1{1-p}\log\operatorname{Tr}(\sigma^p)=\frac1{1-p}\log\sum_{\lambda_i>0}\lambda_i^p\quad(p\in(0,\infty),\ p\ne1),$$
--   and the limits $H_1=H$, $H_0(\sigma)=\log\operatorname{rank}\sigma$, $H_\infty(\sigma)=-\log\|\sigma\|$ (operator norm, the largest eigenvalue for $\sigma\ge0$). For a probability vector $b$, $H_p(b)=H_p(\operatorname{diag}b)$. The minimum output entropies are $H_{\min}(\Phi)=\min_\rho H(\Phi(\rho))$ and $H_{p,\min}(\Phi)=\min_\rho H_p(\Phi(\rho))$ over all input density matrices $\rho$. $\|X\|_{hs}=(\sum_{ij}|X_{ij}|^2)^{1/2}$, $\|v\|_2=(\sum_s|v_s|^2)^{1/2}$.
--
--   **Formalization Note** The order is `p : ℝ≥0∞`. Eigenvalues are the real parts of the roots of the characteristic polynomial (real for Hermitian matrices). $H_{\min}$, $H_{p,\min}$ are infima (`⨅`) over the subtype of density matrices; for a channel the outputs are density matrices, whose entropies are $\ge0$, so the infimum is a true infimum and, by compactness, the paper's minimum.
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Section 1, p. 1, (1.1) and footnote 1; Section 2, p. 3

import Mathlib

open Matrix
open scoped ENNReal ComplexOrder

/-!
# Density matrices, von Neumann and Rényi-`p` entropies, minimum output entropies

Shou–Gorshkov, *A constructive violation of additivity of minimum output von Neumann entropy*,
arXiv:2609.23946v2, Section 1, p. 1, (1.1) and footnote 1; Section 2, p. 3.

All logarithms are natural (footnote 1, p. 1). A density matrix is a positive semidefinite matrix
with trace one (p. 3). For a matrix `σ` with eigenvalues `λ_i` (with multiplicity; for a density
matrix they are real and nonnegative):
* `H(σ) = −Tr(σ log σ) = −Σ λ_i log λ_i` with `0 log 0 = 0` (p. 1);
* `H_p(σ) = (1 − p)⁻¹ log Tr(σ^p) = (1 − p)⁻¹ log Σ_{λ_i > 0} λ_i^p` for `p ∈ (0, ∞)`, `p ≠ 1`;
* at `p = 1, 0, ∞` the limits (p. 1): `H_1 = H` (von Neumann), `H_0 = log rank σ`,
  `H_∞ = −log ‖σ‖` (operator norm, the largest eigenvalue of `σ ≥ 0`).
`H_min(Φ) = min_ρ H(Φ(ρ))` (1.1) and `H_{p,min}(Φ) = min_ρ H_p(Φ(ρ))` over all density matrices `ρ`
of the input space, written as infima (for a channel the outputs are density matrices, the
entropies are `≥ 0`, and the minimum is attained by compactness, so the infimum is the minimum).
-/

namespace ConstructiveMOE

noncomputable section

/-- A density matrix: `ρ ≥ 0` and `Tr ρ = 1` (p. 3). -/
def IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The operator norm `‖X‖ = sup_{‖v‖₂ = 1} ‖X v‖₂` of a square complex matrix. -/
def opNorm {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X‖

/-- The Hilbert–Schmidt (Frobenius) norm `‖X‖_hs = (Σ_{i,j} |X_ij|²)^{1/2}`. -/
def hsNorm {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2)

/-- The Euclidean norm `‖v‖₂ = (Σ_s |v_s|²)^{1/2}` of a complex vector. -/
def vecNorm {n : Type*} [Fintype n] (v : n → ℂ) : ℝ :=
  Real.sqrt (∑ s, ‖v s‖ ^ 2)

/-- The eigenvalues of `σ` with multiplicity: real parts of the roots of the characteristic
polynomial (for a Hermitian matrix these are its real eigenvalues). -/
def spec {n : Type*} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) : Multiset ℝ :=
  σ.charpoly.roots.map Complex.re

/-- The von Neumann entropy `H(σ) = −Tr(σ log σ) = −Σ λ_i log λ_i`, natural logarithm,
`0 log 0 = 0` (p. 1). -/
def vonNeumann {n : Type*} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) : ℝ :=
  ((spec σ).map Real.negMulLog).sum

/-- The Rényi-`p` entropy for `p ∈ [0, ∞]` (p. 1): `(1 − p)⁻¹ log Tr σ^p` for `p ∈ (0, ∞) \ {1}`,
and the limits `H_0 = log rank`, `H_1 = H` (von Neumann), `H_∞ = −log ‖σ‖`. -/
def renyi {n : Type*} [Fintype n] [DecidableEq n] (p : ℝ≥0∞) (σ : Matrix n n ℂ) : ℝ :=
  if p = 0 then Real.log (σ.rank : ℝ)
  else if p = 1 then vonNeumann σ
  else if p = ⊤ then - Real.log (opNorm σ)
  else (1 - p.toReal)⁻¹ *
    Real.log (((spec σ).filter (fun x => 0 < x)).map (fun x => x ^ p.toReal)).sum

/-- `H_p(b) := H_p(diag b)` for a finite probability vector `b`. -/
def renyiVec {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ≥0∞) (b : ι → ℝ) : ℝ :=
  renyi p (Matrix.diagonal fun i => (b i : ℂ))

/-- The minimum output entropy `H_min(Φ) = min_ρ H(Φ(ρ))` over all density matrices `ρ` of the
input space (1.1), written as an infimum. -/
def Hmin {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k]
    (Φ : Matrix n n ℂ → Matrix k k ℂ) : ℝ :=
  ⨅ ρ : {ρ : Matrix n n ℂ // IsDensity ρ}, vonNeumann (Φ ρ.1)

/-- The minimum output Rényi-`p` entropy `H_{p,min}(Φ) = min_ρ H_p(Φ(ρ))` over all density matrices
`ρ` of the input space (p. 1), written as an infimum. -/
def Hpmin {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (p : ℝ≥0∞)
    (Φ : Matrix n n ℂ → Matrix k k ℂ) : ℝ :=
  ⨅ ρ : {ρ : Matrix n n ℂ // IsDensity ρ}, renyi p (Φ ρ.1)

end

end ConstructiveMOE


