-- Prove2me | Definitions.hex_ed.hex_6f.Def_RenyiNonaddAllP_Basic
-- name    : RenyiNonaddAllP_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:57.482018+00:00
-- url     : https://prove2.me/theorems/ed6fae98-b7de-55f8-931c-4a841ac7304c
-- title:
--   Rényi entropy $S_p$ (nats), $S^{\min}_p$, spectrum, Choi matrix, quantum channels, conjugate channel, $\lambda_{\max}$
-- statement:
--   Finite-dimensional objects of Section II (p. 5) and Eq. (3) (p. 2).
--
--   - The **spectrum** of a square complex matrix: the roots of its characteristic polynomial (real parts), with multiplicity; for Hermitian matrices these are the eigenvalues.
--   - The **Rényi entropy** of a finite family of weights $m$: $S_p(m)=\frac{1}{1-p}\log\sum_x x^p$ for $p\ne1$ and $S_1(m)=-\sum_x x\log x$, natural logarithm, $0^p=0$, $0\log0=0$; for a matrix $S_p(\rho)$ is $S_p$ of its spectrum, i.e. $\frac1{1-p}\log\operatorname{Tr}\rho^p$ and $-\operatorname{Tr}\rho\log\rho$ on density matrices; $S_p$ of a vector $v$ is $S_p$ of its entries.
--   - $S^{\min}_p(\Phi)=\min_{\rho\in D(A)}S_p(\Phi(\rho))$ over all density matrices $\rho$ of the input space.
--   - The **Choi matrix** $J_\Phi=\sum_{a,b}|a\rangle\langle b|\otimes\Phi(|a\rangle\langle b|)$ (input factor first) and **quantum channels**: linear maps with $J_\Phi\ge0$ that preserve the trace (equivalently $\operatorname{Tr}_BJ_\Phi=I_A$).
--   - The **conjugate channel** $\overline\Phi(X)=\overline{\Phi(\overline X)}$ (entrywise conjugation in the standard bases).
--   - $\lambda_{\max}(M)$, the largest eigenvalue (supremum of the spectrum).
--
--   **Formalization Note** $S^{\min}_p$ is a real `sInf` over a nonempty set bounded below by $0$ (attained by compactness). Density matrices, partial traces, $\psi^+_n$ and norms are the published `SuperaddPerm` definitions; $\Phi\otimes\Psi$ is the published `QFairEx.kronMap`.
-- source:
--   D. Leung, B. Lovitz, I. Nechita and P. Wu, arXiv:2607.15210v2, Section II-VI and Appendices A-C (see the module header)

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics

/-!
# Rényi entropies, minimum output entropy and channels

D. Leung, B. Lovitz, I. Nechita, P. Wu, *Counterexamples to additivity of minimum output
`p`-Rényi entropy of quantum channels for all `p ≥ 0`*, arXiv:2607.15210v2, Section II, p. 5
(PDF 5), and Eq. (3), p. 2.

* the spectrum (eigenvalues with multiplicity) of a square complex matrix;
* the Rényi entropy `S_p(ρ) = log Tr(ρ^p) / (1 − p)` for `p ≠ 1` and `S_1(ρ) = −Tr ρ log ρ`
  (natural logarithm, `0^p = 0`, `0 log 0 = 0`), of a matrix and of a finite list of weights;
* `S^min_p(Φ) = min_{ρ ∈ D(A)} S_p(Φ(ρ))`;
* the Choi matrix `J_Φ = Σ_{a,b} |a⟩⟨b| ⊗ Φ(|a⟩⟨b|)` and quantum channels (`J_Φ ≥ 0`, trace
  preserving);
* the conjugate channel `Φ̄(X) = conj(Φ(conj X))` (the tensor product `Φ ⊗ Ψ` on all of
  `M_{n₁} ⊗ M_{n₂}`, entangled inputs included, is the published `QFairEx.kronMap`);
* the largest eigenvalue `λ_max`.

Density matrices, partial trace over the second factor, entrywise conjugation, `ψ⁺_n`, the trace
and operator norms are the published `SuperaddPerm` definitions.
-/

noncomputable section

namespace RenyiNonaddAllP

open Matrix
open scoped Kronecker ComplexOrder

/-- The spectrum of a square complex matrix as a multiset of reals: the real parts of the roots
of the characteristic polynomial, with multiplicity. For a Hermitian matrix these are exactly its
eigenvalues with multiplicity (`card = n`). -/
def spec {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : Multiset ℝ :=
  M.charpoly.roots.map Complex.re

/-- The Rényi entropy of a finite family of weights `m` (a multiset of reals), natural logarithm
(arXiv:2607.15210v2, p. 5): `S_p(m) = log (Σ x^p) / (1 − p)` for `p ≠ 1` (`Real.rpow`, so
`0^p = 0` for `p > 0`), and `S_1(m) = −Σ x log x` (`Real.negMulLog`, `0 log 0 = 0`). -/
def renyiM (p : ℝ) (m : Multiset ℝ) : ℝ :=
  if p = 1 then (m.map Real.negMulLog).sum
  else Real.log (m.map fun x => x ^ p).sum / (1 - p)

/-- The Rényi entropy `S_p(ρ)` of a matrix: `renyiM` of its spectrum (p. 5). On a density matrix
this is `log Tr(ρ^p)/(1 − p)` (`p ≠ 1`) and `−Tr ρ log ρ` (`p = 1`). -/
def renyi {n : Type*} [Fintype n] [DecidableEq n] (p : ℝ) (ρ : Matrix n n ℂ) : ℝ :=
  renyiM p (spec ρ)

/-- The Rényi entropy of a vector `v : ι → ℝ` (a probability vector in every use). -/
def renyiVec {ι : Type*} [Fintype ι] (p : ℝ) (v : ι → ℝ) : ℝ :=
  renyiM p (Finset.univ.val.map v)

/-- The minimum output `p`-Rényi entropy `S^min_p(Φ) = min_{ρ ∈ D(A)} S_p(Φ(ρ))`
(arXiv:2607.15210v2, Eq. (3), p. 2; p. 5), over all density matrices of the input space. -/
def Smin {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B] (p : ℝ)
    (Φ : Matrix A A ℂ → Matrix B B ℂ) : ℝ :=
  sInf ((fun ρ => renyi p (Φ ρ)) '' {ρ | SuperaddPerm.IsDensity ρ})

/-- The (unnormalized) Choi matrix `J_Φ = Σ_{a,b} |a⟩⟨b| ⊗ Φ(|a⟩⟨b|)`, input factor first
(p. 5): `(J_Φ)_{(a,i),(b,j)} = Φ(|a⟩⟨b|)_{ij}`. -/
def choi {A B : Type*} [DecidableEq A] (Φ : Matrix A A ℂ → Matrix B B ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  fun x y => Φ (Matrix.single x.1 y.1 1) x.2 y.2

/-- A quantum channel `B(A) → B(B)`: a linear map whose Choi matrix is positive semidefinite
(complete positivity) and which preserves the trace (p. 5: "`Φ` is a quantum channel iff
`J_Φ ≥ 0` and `Tr_B J_Φ = I_A`"). -/
def IsChannel {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  (choi Φ).PosSemidef ∧ ∀ X, (Φ X).trace = X.trace

/-- The conjugate map `Φ̄(X) = conj(Φ(conj X))`, entrywise complex conjugation in the standard
bases (p. 5). -/
def conjChan {A B : Type*} (Φ : Matrix A A ℂ → Matrix B B ℂ) (X : Matrix A A ℂ) :
    Matrix B B ℂ :=
  SuperaddPerm.conjMat (Φ (SuperaddPerm.conjMat X))

/-- The largest eigenvalue `λ_max(M)` of a Hermitian matrix: the supremum of its spectrum. -/
def lamMax {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) : ℝ :=
  sSup {x : ℝ | x ∈ spec M}

end RenyiNonaddAllP


