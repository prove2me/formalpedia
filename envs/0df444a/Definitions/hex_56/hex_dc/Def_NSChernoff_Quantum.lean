-- Prove2me | Definitions.hex_56.hex_dc.Def_NSChernoff_Quantum
-- name    : NSChernoff_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:19.81149+00:00
-- url     : https://prove2.me/theorems/56dcc304-9e34-5671-b579-4bfdea6d38e0
-- title:
--   Density matrices, tensor powers ρ^{⊗n}, test projections, quantum Bayesian error Err, matrix powers and Tr[ρ0^{1−s}ρ1^s], spectral representations and the Nussbaum–Szkoła distributions (11)
-- statement:
--   Let $\iota$ be a finite index type, $H=\mathbb C^\iota$ ($d=|\iota|$).
--
--   1. **Density matrix (p. 3).** A positive semidefinite complex matrix $\rho$ with $\operatorname{Tr}\rho=1$.
--   2. **Test projection (pp. 3–4).** A Hermitian idempotent matrix (orthogonal projection).
--   3. **Tensor power (p. 4).** $\rho^{\otimes n}$ is the matrix indexed by $\mathrm{Fin}\,n\to\iota$ with entries $\rho^{\otimes n}(f,g)=\prod_k\rho(f_k,g_k)$.
--   4. **Quantum Bayesian error (p. 4).** $\mathrm{Err}(r)=\tfrac12\operatorname{Re}\operatorname{Tr}[r\sigma_0+(1-r)\sigma_1]$; for $n$ copies, $\sigma_i=\rho_i^{\otimes n}$.
--   5. **Powers (p. 7).** $\rho^t$ by the functional calculus with $x\mapsto x^t$ ($0^0=1$, so $\rho^0=1$); $\hat A(s)=\operatorname{Re}\operatorname{Tr}[\rho_0^{1-s}\rho_1^s]$ and the quantum Chernoff bound $\inf_{0\le s\le1}\log\hat A(s)$ in $[-\infty,\infty]$.
--   6. **Spectral representation (p. 8).** $\rho=\sum_i\lambda_i|x_i\rangle\langle x_i|$ for an orthonormal basis $(x_i)$ of $H$ and real $\lambda_i$.
--   7. **(11), p. 9.** $p_{i,j}=\lambda_i|\langle x_i|y_j\rangle|^2$, $q_{i,j}=\gamma_j|\langle x_i|y_j\rangle|^2$ on $\iota\times\iota$.
--   8. **Δ on $d^2$ points.** $\Delta(P,Q)$ of (6) for the measures $\sum_xp(x)\delta_x$, $\sum_xq(x)\delta_x$ on a finite set with the σ-algebra of all subsets.
--
--   **Formalization Note** Logarithms of nonnegative reals use `elog x = ENNReal.log (ENNReal.ofReal x)` with $\log0=-\infty$. The inner product is conjugate linear in its first argument, as $\langle x|y\rangle$.
-- source:
--   arXiv:quant-ph/0607216v2, Section 2, pp. 3-4 and 7; Section 3, Eq. (11), pp. 8-9

import Mathlib
import Definitions.hex_47.hex_f1.Def_NSChernoff_Classical

open MeasureTheory
open scoped ENNReal InnerProductSpace ComplexOrder

/-!
Quantum objects of M. Nussbaum and A. Szkoła, *The Chernoff lower bound for symmetric quantum
hypothesis testing*, arXiv:quant-ph/0607216v2, Section 2 (pp. 3–7) and Section 3 (pp. 8–10).

Conventions.
* `H = ℂ^d` is modelled as `ι → ℂ` for an arbitrary finite index type `ι` (`d = |ι|`); operators on
  `H` are matrices `Matrix ι ι ℂ`, and operators on `H^{⊗n}` are matrices indexed by `Fin n → ι`.
* A density matrix (p. 3) is a positive semidefinite (hence self-adjoint) complex matrix of trace one.
* `ρ^{⊗n}` is the `n`-fold Kronecker power, `ρ^{⊗n}(f, g) = ∏_k ρ(f k, g k)` (p. 4).
* A test projection is a test `0 ≤ r ≤ 1` that is an orthogonal projection, i.e. a Hermitian
  idempotent matrix (pp. 3–4).
* `ρ^t` is the continuous functional calculus `cfc (x ↦ x ^ t) ρ` with `Real.rpow`, so `0 ^ 0 = 1`
  and `ρ^0 = 1`; for a density matrix with spectral representation `ρ = Σ λ_i |x_i⟩⟨x_i|` it equals
  `Σ λ_i^t |x_i⟩⟨x_i|`.
* `|x⟩⟨x|` is the rank-one matrix `(x a · conj (x b))_{a,b}`; `⟨x|y⟩` is the inner product of
  `EuclideanSpace ℂ ι` (conjugate linear in `x`).
* Logarithms of nonnegative reals are taken in `EReal` with `log 0 = −∞` (`elog`).
-/

noncomputable section

namespace NSChernoff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A density matrix (p. 3): complex, self-adjoint, positive semidefinite, trace one. -/
def IsDensityMatrix (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A test projection (pp. 3–4, Theorem 2.2): an orthogonal projection, i.e. a Hermitian idempotent
matrix (it is then a test, `0 ≤ r ≤ 1`). -/
def IsTestProjection {κ : Type*} [Fintype κ] (r : Matrix κ κ ℂ) : Prop :=
  r.IsHermitian ∧ r * r = r

/-- The `n`-fold tensor (Kronecker) power `ρ^{⊗n}` (p. 4), a `d^n × d^n` matrix indexed by
`Fin n → ι`: `ρ^{⊗n}(f, g) = ∏_{k < n} ρ(f k, g k)`. -/
def tensorPow (ρ : Matrix ι ι ℂ) (n : ℕ) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun f g => ∏ k, ρ (f k) (g k)

/-- The quantum Bayesian error probability (p. 4) of a test `r` for the hypotheses `σ0, σ1`:
`Err(r) = ½ Tr[r σ0 + (1 − r) σ1]` (real part of the trace; the trace is real for Hermitian `r`).
For `n` copies, `σ_i = ρ_i^{⊗n}`. -/
def qErr {κ : Type*} [Fintype κ] [DecidableEq κ] (σ0 σ1 r : Matrix κ κ ℂ) : ℝ :=
  2⁻¹ * (Matrix.trace (r * σ0 + (1 - r) * σ1)).re

/-- The matrix power `ρ^t` of a positive semidefinite matrix by the continuous functional calculus
(spectral decomposition), with `Real.rpow` (`0 ^ 0 = 1`, so `ρ^0 = 1`). -/
def matPow (ρ : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => x ^ t) ρ

/-- The quantum Chernoff target `Â(s) = Tr[ρ0^{1−s} ρ1^s]` (p. 7), as a real number (real part of
the trace, which is real and in `[0, 1]` for density matrices). -/
def chernoffTrace (ρ0 ρ1 : Matrix ι ι ℂ) (s : ℝ) : ℝ :=
  (Matrix.trace (matPow ρ0 (1 - s) * matPow ρ1 s)).re

/-- The natural logarithm of a nonnegative real in `EReal`, with `log 0 = −∞` (negative inputs,
which never occur in this mission, are sent to `−∞` as well). -/
def elog (x : ℝ) : EReal :=
  ENNReal.log (ENNReal.ofReal x)

/-- The quantum Chernoff bound `inf_{0 ≤ s ≤ 1} log Tr[ρ0^{1−s} ρ1^s]` (r.h.s. of (9)) in `EReal`. -/
def quantumChernoffExponent (ρ0 ρ1 : Matrix ι ι ℂ) : EReal :=
  ⨅ s ∈ Set.Icc (0 : ℝ) 1, elog (chernoffTrace ρ0 ρ1 s)

/-- The rank-one matrix `|v⟩⟨v|`, entries `v a · conj (v b)`. -/
def ketBra (v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun a b => v a * star (v b)

/-- A spectral representation `ρ = Σ_i λ_i |x_i⟩⟨x_i|` (p. 8) over an orthonormal basis `x` of
eigenvectors with real eigenvalues `λ` (any choice; eigenvalues may repeat or vanish). -/
def IsSpectralDecomp (ρ : Matrix ι ι ℂ) (x : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι))
    (ev : ι → ℝ) : Prop :=
  ρ = ∑ i, (ev i : ℂ) • ketBra (x i)

/-- The overlap `|⟨x_i|y_j⟩|²`. -/
def overlap (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (i j : ι) : ℝ :=
  ‖⟪x i, y j⟫_ℂ‖ ^ 2

/-- (11), p. 9: the Nussbaum–Szkoła distribution `p_{i,j} = λ_i |⟨x_i|y_j⟩|²` on `ι × ι`. -/
def nsP (ev : ι → ℝ) (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) : ι × ι → ℝ :=
  fun ij => ev ij.1 * overlap x y ij.1 ij.2

/-- (11), p. 9: the Nussbaum–Szkoła distribution `q_{i,j} = γ_j |⟨x_i|y_j⟩|²` on `ι × ι`. -/
def nsQ (ev : ι → ℝ) (x y : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) : ι × ι → ℝ :=
  fun ij => ev ij.2 * overlap x y ij.1 ij.2

/-- The classical minimal Bayesian error `Δ(P, Q)` of (6) for two (nonnegative) weight functions `p, q`
on a finite set `X`, viewed as the measures `Σ_x p(x) δ_x`, `Σ_x q(x) δ_x` on `X` with the σ-algebra of
all subsets (the "probability measures on d² elements" of p. 9). -/
def discreteBayesErr {X : Type*} [Fintype X] (p q : X → ℝ) : ℝ≥0∞ :=
  letI : MeasurableSpace X := ⊤
  bayesErr (∑ x, ENNReal.ofReal (p x) • Measure.dirac x) (∑ x, ENNReal.ofReal (q x) • Measure.dirac x)

end NSChernoff


