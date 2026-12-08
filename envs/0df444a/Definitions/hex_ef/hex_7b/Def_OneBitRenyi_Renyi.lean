-- Prove2me | Definitions.hex_ef.hex_7b.Def_OneBitRenyi_Renyi
-- name    : OneBitRenyi_Renyi
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:38.486647+00:00
-- url     : https://prove2.me/theorems/ef7bea27-fede-586d-944b-6f060aef1776
-- title:
--   Rényi entropy $H_p$ for $p\in[0,\infty]$, density matrices, $H_{\min,p}$, operator and Hilbert–Schmidt norms, majorization
-- statement:
--   All logarithms are natural. For a Hilbert space $\mathbb C^n$, $\mathcal D(\mathbb C^n)=\{\rho\ge0,\ \mathrm{Tr}\,\rho=1\}$. For a matrix $\rho$ with eigenvalues $\lambda_i$ (with multiplicity) and an order $p\in[0,\infty]$,
--
--   $$
--   H_p(\rho)=\frac{1}{1-p}\log\sum_{\lambda_i>0}\lambda_i^{p}\quad(0<p<\infty,\ p\ne1),\qquad
--   H_0(\rho)=\log\operatorname{rank}\rho,\quad H_1(\rho)=-\sum_i\lambda_i\log\lambda_i,\quad H_\infty(\rho)=-\log\|\rho\| ,
--   $$
--
--   with $0\log0=0$ and $\|\cdot\|$ the operator norm ($\|\rho\|=\lambda_{\max}(\rho)$ for $\rho\ge0$). For a probability vector $q$, $H_p(q)=H_p(\mathrm{diag}\,q)$. The minimum output Rényi entropy of a map $\Phi$ is $H_{\min,p}(\Phi)=\min_{\rho\in\mathcal D(\mathbb C^n)}H_p(\Phi(\rho))$. The Hilbert–Schmidt norm is $\|X\|_{HS}=(\sum_{i,j}|X_{ij}|^2)^{1/2}$. A real vector $x$ is majorized by $y$ (same length) if the sum of the $k$ largest entries of $x$ is at most that of $y$ for every $k$, with equal totals.
--
--   **Formalization Note** The order is `p : ℝ≥0∞`. Eigenvalues with multiplicity are the real parts of the roots of the characteristic polynomial (real for Hermitian matrices). $H_{\min,p}$ is the infimum over all density matrices of the input; on density outputs $H_p\ge0$, so it is the true infimum, and the paper notes it is attained (p. 6). $\mathrm{Tr}\,\rho^p$ is written through the positive eigenvalues, as in the proof of Lemma 3.1.
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Section 3.1, p. 6

import Mathlib

open Matrix
open scoped ENNReal ComplexOrder

/-!
# Rényi entropies at every order `p ∈ [0, ∞]`, density matrices, minimum output entropy,
# operator and Hilbert–Schmidt norms, majorization

Zhen–Zhu–Chen–Wang, *Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity
Simultaneously at All Orders*, arXiv:2609.18747v1, Section 3.1, p. 6.

Logarithms are natural (p. 3). The order `p` ranges over `ℝ≥0∞ = [0, ∞]`. For a matrix `ρ` with
eigenvalues `λ_i` (the roots of its characteristic polynomial, with multiplicity; for a density
matrix they are real and nonnegative):
* `H_p(ρ) = (1 − p)⁻¹ log Σ_{λ_i > 0} λ_i^p` for `p ∈ (0, ∞)`, `p ≠ 1` (this is `(1 − p)⁻¹ log Tr ρ^p`);
* `H_0(ρ) = log rank ρ`;
* `H_1(ρ) = −Tr ρ log ρ = −Σ λ_i log λ_i` with `0 log 0 = 0`;
* `H_∞(ρ) = −log ‖ρ‖` (operator norm, `= −log λ_max(ρ)` for `ρ ≥ 0`).
`H_p(q) := H_p(diag q)` for a probability vector `q`. `H_{min,p}(Φ) = min_{ρ ∈ D(H_in)} H_p(Φ(ρ))`,
written as an infimum over all density matrices of the input space (the paper notes that the
minimum is attained; on density outputs `H_p ≥ 0`, so the real infimum is the true one).
-/

namespace OneBitRenyi

noncomputable section

/-- The operator norm `‖X‖ = sup_{‖v‖₂ = 1} ‖X v‖₂` of a square complex matrix (p. 6). -/
def opNorm {n : Type*} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) X‖

/-- The Hilbert–Schmidt norm `‖X‖_HS = (Tr X* X)^{1/2} = (Σ_{i,j} |X_ij|²)^{1/2}` (p. 6). -/
def hsNorm {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2)

/-- The state space `D(H) = {ρ : ρ ≥ 0, Tr ρ = 1}` (p. 6). -/
def IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The eigenvalues of `ρ` with multiplicity (real parts of the roots of the characteristic
polynomial; for a Hermitian matrix these are its real eigenvalues). -/
def spec {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) : Multiset ℝ :=
  ρ.charpoly.roots.map Complex.re

/-- The Rényi entropy `H_p(ρ)` for `p ∈ [0, ∞]` with the endpoint conventions of p. 6. -/
def renyi {n : Type*} [Fintype n] [DecidableEq n] (p : ℝ≥0∞) (ρ : Matrix n n ℂ) : ℝ :=
  if p = 0 then Real.log (ρ.rank : ℝ)
  else if p = 1 then ((spec ρ).map Real.negMulLog).sum
  else if p = ⊤ then - Real.log (opNorm ρ)
  else (1 - p.toReal)⁻¹ *
    Real.log (((spec ρ).filter (fun x => 0 < x)).map (fun x => x ^ p.toReal)).sum

/-- `H_p(q) := H_p(diag(q_1, …, q_ℓ))` for a finite probability vector `q` (p. 6). -/
def renyiProb {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ≥0∞) (q : ι → ℝ) : ℝ :=
  renyi p (Matrix.diagonal fun i => (q i : ℂ))

/-- The minimum output Rényi entropy `H_{min,p}(Φ) = min_{ρ ∈ D(C^n)} H_p(Φ(ρ))` (p. 6), as the
infimum over all density matrices of the input space. -/
def Hmin {n k : Type*} [Fintype n] [Fintype k] [DecidableEq k] (p : ℝ≥0∞)
    (Φ : Matrix n n ℂ → Matrix k k ℂ) : ℝ :=
  ⨅ ρ : {ρ : Matrix n n ℂ // IsDensity ρ}, renyi p (Φ ρ.1)

/-- The sum of the `k` largest entries of a finite family of reals (all of them if `k` exceeds
its size). -/
def topSum (k : ℕ) (s : Multiset ℝ) : ℝ := ((s.sort).reverse.take k).sum

/-- Majorization `x ≺ y` of two real vectors of the same length (given as multisets of their
entries): for every `k` the `k` largest entries of `x` sum to at most those of `y`, with equal
totals. -/
def Majorized (x y : Multiset ℝ) : Prop :=
  Multiset.card x = Multiset.card y ∧ (∀ k : ℕ, topSum k x ≤ topSum k y) ∧ x.sum = y.sum

end

end OneBitRenyi


