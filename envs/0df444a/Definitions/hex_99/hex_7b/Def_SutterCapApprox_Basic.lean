-- Prove2me | Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
-- name    : SutterCapApprox_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:30.739486+00:00
-- url     : https://prove2.me/theorems/997bb231-e139-534f-a4ae-6aacfffc2b65
-- title:
--   Frobenius norm and inner product, $\lambda_{\min}$, $2^{-\lambda}$, Shannon entropy in bits, the ball $\Lambda$ and its projection $\pi_\Lambda$, Frobenius gradients
-- statement:
--   Notation of the paper (pp. 2-3, 5-7). Logarithms are base 2; $H^M$ is the real vector space of Hermitian $M\times M$ complex matrices.
--
--   - **Frobenius norm and inner product**: $\|A\|_F=(\sum_{ij}|A_{ij}|^2)^{1/2}$, $\langle A,B\rangle_F=\operatorname{Re}\operatorname{tr}A^\dagger B$ (real on $H^M$).
--   - **Smallest eigenvalue** $\min\operatorname{spec}(A)$ of a Hermitian matrix.
--   - **Matrix power** $2^{-\lambda}$ of $\lambda\in H^M$ by the spectral calculus.
--   - **Shannon entropy** $H(p)=-\sum_i p_i\log p_i$ (bits, $0\log0=0$).
--   - **The ball** $\Lambda=\{\lambda\in H^M:\|\lambda\|_F\le r\}$ with $r=M\log(\gamma^{-1}\vee e)$ (Lemma 2.5), and the projection $\pi_\Lambda(B)=B$ if $\|B\|_F\le r$, $rB/\|B\|_F$ otherwise; this is the formula $U\operatorname{diag}(\pi_\Lambda(\varsigma(B)))V^\top$ of Proposition 2.10 since $\|\varsigma(B)\|_2=\|B\|_F$. The vector projection $\pi_\Lambda(x)=rx/\|x\|_2$ if $\|x\|_2>r$, $x$ otherwise.
--   - **Gradient on $H^M$**: $g$ is the gradient of $f:H^M\to\mathbb R$ at $\lambda$ when $f(\lambda+h)=f(\lambda)+\langle g,h\rangle_F+o(\|h\|_F)$ for $h\to0$ in $H^M$; a gradient map is continuous at $\lambda$ for the Frobenius norm.
--
--   **Formalization Note** $\min\operatorname{spec}$ and $2^{-\lambda}$ return junk values on non-Hermitian input; every statement applies them to Hermitian matrices.
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Notation pp. 2-3; Lemma 2.5, p. 5; Proposition 2.10 and Algorithm 1, pp. 6-7

import Mathlib
import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy

set_option autoImplicit false

/-!
# Notation of Sutter–Sutter–Mohajerin Esfahani–Renner (arXiv:1407.8202v1, pp. 2-3, 5-7)

D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, *Efficient Approximation of Quantum
Channel Capacities*, arXiv:1407.8202v1, Notation (pp. 2-3), Lemma 2.5 (p. 5), Proposition 2.10
and Algorithm 1 (pp. 6-7).

* `log` is base 2 throughout (`Real.logb 2`); `ln` is `Real.log`.
* `H^M` is the real vector space of Hermitian `M × M` complex matrices, written as matrices
  `A : Matrix (Fin M) (Fin M) ℂ` with `A.IsHermitian`.
* Density matrices, the trace norm `‖A‖_tr = tr √(A†A)`, the operator norm and the spectral
  calculus `f(A)` are the published `SuperaddPerm.IsDensity`, `SuperaddPerm.traceNorm`,
  `SuperaddPerm.opNorm` and `SuperaddPerm.hermFun`.
* The von Neumann entropy `H(ρ) = −tr ρ log ρ` in bits is the published
  `ShadowTomography.QuantumLB.vnEntropy`.
-/

noncomputable section

namespace SutterCapApprox

open Matrix

/-- The Frobenius norm `‖A‖_F = (tr A†A)^{1/2} = (∑_{ij} |A_{ij}|²)^{1/2}` (p. 2). -/
def frobNorm {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2)

/-- The Frobenius inner product `⟨A, B⟩_F = tr A†B`, real part (it is real on `H^M`) (p. 2). -/
def frobInner {n : Type} [Fintype n] (A B : Matrix n n ℂ) : ℝ :=
  (Aᴴ * B).trace.re

/-- The smallest eigenvalue `min spec(A)` of a Hermitian matrix (`0` on non-Hermitian input, never
used: every use is on a density matrix). -/
def minEig {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  if h : A.IsHermitian then ⨅ i, h.eigenvalues i else 0

/-- The matrix power `2^{−λ}` of a Hermitian `λ` by the spectral calculus (pp. 4-5, (8)-(10)). -/
def pow2neg {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : Matrix n n ℂ :=
  SuperaddPerm.hermFun (fun x => (2 : ℝ) ^ (-x)) A

/-- The Shannon entropy in bits `H(p) = −∑ pᵢ log pᵢ` (`0 log 0 = 0`) (p. 2). -/
def shannonEnt {ι : Type} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (p i) / Real.log 2

/-- The radius `M log(γ⁻¹ ∨ e)` of the ball `Λ` (Lemma 2.5, p. 5; Lemma 3.7, p. 12; Section 4). -/
def lamRadius (M : ℕ) (γ : ℝ) : ℝ :=
  (M : ℝ) * Real.logb 2 (max γ⁻¹ (Real.exp 1))

/-- The Frobenius ball `Λ = {λ ∈ H^M : ‖λ‖_F ≤ r}` (Lemma 2.5, p. 5; Proposition 2.10, p. 6). -/
def LamBall (M : ℕ) (r : ℝ) : Set (Matrix (Fin M) (Fin M) ℂ) :=
  {A | A.IsHermitian ∧ frobNorm A ≤ r}

/-- The projection `π_Λ` onto the Frobenius ball of radius `r` (Proposition 2.10, p. 6):
`π_Λ(B) = B` if `‖B‖_F ≤ r` and `r B / ‖B‖_F` otherwise. This is the paper's formula
`U diag(π_Λ(ς(B))) V^⊤`, since `‖ς(B)‖₂ = ‖B‖_F`. -/
def projBall {n : Type} [Fintype n] (r : ℝ) (B : Matrix n n ℂ) : Matrix n n ℂ :=
  if frobNorm B ≤ r then B else (r / frobNorm B) • B

/-- The projection `π_Λ(x)` onto the Euclidean ball of radius `r` in `ℝ^M`
(Proposition 2.10, p. 7): `r x/‖x‖₂` if `‖x‖₂ > r`, `x` otherwise. -/
def projVec {n : Type} [Fintype n] (r : ℝ) (x : n → ℝ) : n → ℝ :=
  if r < Real.sqrt (∑ i, x i ^ 2) then (r / Real.sqrt (∑ i, x i ^ 2)) • x else x

/-- `g ∈ H^M` is the gradient of `f : H^M → ℝ` at `λ ∈ H^M` with respect to the Frobenius inner
product: `f(λ + h) = f(λ) + ⟨g, h⟩_F + o(‖h‖_F)` as `h → 0` in `H^M`. -/
def HasFrobGradientAt {n : Type} [Fintype n] (f : Matrix n n ℂ → ℝ) (g lam : Matrix n n ℂ) :
    Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : Matrix n n ℂ, h.IsHermitian → frobNorm h < δ →
    |f (lam + h) - f lam - frobInner g h| ≤ ε * frobNorm h

/-- The gradient map `G : H^M → H^M` is continuous at `λ ∈ H^M` for the Frobenius norm. -/
def FrobContinuousAt {n : Type} [Fintype n] (G : Matrix n n ℂ → Matrix n n ℂ)
    (lam : Matrix n n ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ μ : Matrix n n ℂ, μ.IsHermitian → frobNorm (μ - lam) < δ →
    frobNorm (G μ - G lam) < ε

end SutterCapApprox


