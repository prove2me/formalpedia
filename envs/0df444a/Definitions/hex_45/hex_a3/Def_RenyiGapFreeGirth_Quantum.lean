-- Prove2me | Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
-- name    : RenyiGapFreeGirth_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:44.412487+00:00
-- url     : https://prove2.me/theorems/45a33b63-0f88-5e55-99da-21ec4936d586
-- title:
--   States, Rényi entropies $H_p$ ($0<p\le\infty$), $H_{\min,p}$, majorization, channels, $\Phi^{\otimes2}$, Bell state, $\Delta_p$, the channel form (2)
-- statement:
--   All matrix algebras are complex; $\tau_n=n^{-1}\mathrm{Tr}$. $\mathcal D(\mathbb C^n)=\{\rho\succeq0,\ \mathrm{Tr}\rho=1\}$. The operator norm $\|X\|$ is the largest singular value, $\|X\|_{HS}=(\mathrm{Tr}X^*X)^{1/2}$, $\|X\|_1=\mathrm{Tr}|X|$ (sum of singular values). For a state $\rho$ with eigenvalue vector $\lambda(\rho)$,
--
--   $$H_p(\rho)=\frac{1}{1-p}\log\mathrm{Tr}\rho^p\ (0<p<\infty,\ p\ne1),\qquad H_1(\rho)=-\mathrm{Tr}\rho\log\rho,\qquad H_\infty(\rho)=-\log\|\rho\|,$$
--
--   natural logarithms, $0\log0=0$; the same formulas define $H_p(x)$ for a probability vector $x$. The minimum output entropy is $H_{\min,p}(\Phi)=\min_{\rho\in\mathcal D(\mathbb C^n)}H_p(\Phi(\rho))$. For vectors of equal length, $x\prec y$ means $\sum_{i\le j}x^\downarrow_i\le\sum_{i\le j}y^\downarrow_i$ for all $j$ with equal totals; $x^{\otimes r}$ is the tensor power. A channel is a completely positive trace-preserving linear map. With $\Omega_n=|\Omega_n\rangle\langle\Omega_n|$, $|\Omega_n\rangle=n^{-1/2}\sum_j|j,j\rangle$, the additivity gap is $\Delta_p(\Phi;\Omega_n)=2H_{\min,p}(\Phi)-H_p(\Phi^{\otimes2}(\Omega_n))$ (1). For real matrices $W_s$ ($s$ in a set of size $D$) and a real $F$, the channel form (2) is
--
--   $$[\Phi_F(X)]_{st}=\tfrac1D\mathrm{Tr}(W_sFXFW_t^*)+\tfrac{\delta_{st}}D\mathrm{Tr}((I_n-F^2)X).$$
--
--   $h_b(t)=-t\log t-(1-t)\log(1-t)$. A complex number is real algebraic if it is real and algebraic over $\mathbb Q$; a map has real algebraic entries if all coefficients $[\Phi(E_{ij})]_{st}$ are.
--
--   **Formalization Note** Orders are `WithTop ℝ` ($\top=\infty$). $H_p$ of a matrix is computed from Mathlib's eigenvalues of a Hermitian matrix (value $0$ on non-Hermitian input, never used). $H_{\min,p}$ is the infimum of the output entropies over all states; for a nonempty input space this set is nonempty and bounded below by $0$, and the paper notes the minimum is attained. The sum of the $j$ largest entries is the supremum of $\sum_{i\in s}x_i$ over $j$-element sets $s$. Complete positivity is positivity of the Choi matrix; $\Phi^{\otimes2}$ is written by its action on matrix units (exact for linear $\Phi$).
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Section 2, Eqs. (1)-(2), p. 3; Section 3.1, pp. 4-5; Section 3.2, p. 5

import Mathlib

open Matrix
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-!
# States, norms, Rényi entropies, minimum output entropy, channels of the form (2)

Zhen, Chen, Wang, *Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via
Direct Products of Free Groups and High-Girth Graphs*, arXiv:2610.06533v1, Section 2, Eqs. (1)-(2),
p. 3; Section 3.1, pp. 4-5; Section 3.2 (majorization), p. 5.

* `IsState ρ` : `ρ ∈ D(ℂⁿ)`, i.e. `ρ ⪰ 0` and `Tr ρ = 1`.
* `spec ρ` : the eigenvalue vector `λ(ρ)` of a Hermitian matrix (Mathlib's `eigenvalues`, listed in
  an unspecified order; every use below is invariant under reordering).
* `traceNorm X = Tr |X|` (sum of singular values), `opNorm X = ‖X‖` (largest singular value),
  `hsNorm X = (Tr X*X)^{1/2}`, `ntr M = τₙ(M) = n⁻¹ Tr M`.
* `renyiVec p x` : the Rényi entropy of a nonnegative vector `x` at order `p ∈ (0, ∞]`
  (`p : WithTop ℝ`, `⊤ = ∞`): `log (∑ xᵢ^p) / (1 − p)` for `p ≠ 1`, `−∑ xᵢ log xᵢ` at `p = 1`
  (`0 log 0 = 0`), `−log maxᵢ xᵢ` at `p = ∞`. `renyi p ρ = renyiVec p (λ(ρ))`; at `p = ∞` this is
  `−log ‖ρ‖` for a state.
* `Hmin Φ p = min_{ρ ∈ D(ℂⁿ)} H_p(Φ(ρ))`, written as the infimum of the (nonempty, bounded below by
  `0`) set of output entropies; the paper notes the minimum is attained.
* `Majorized x y` : `x ≺ y` (partial sums of the decreasing rearrangements, equal totals).
* `IsChannel Φ` : `Φ` is linear, completely positive (Choi matrix positive semidefinite) and trace
  preserving.
* `tensorSq Φ` : `Φ^{⊗2}` on `M_n ⊗ M_n`; `bell ι = Ωₙ = |Ωₙ⟩⟨Ωₙ|`, `|Ωₙ⟩ = n^{-1/2} ∑ |j, j⟩`.
* `gap Φ p = Δ_p(Φ; Ωₙ) = 2 H_min,p(Φ) − H_p(Φ^{⊗2}(Ωₙ))` (1).
* `chanForm W F` : the channel form (2),
  `[Φ_F(X)]_{st} = D⁻¹ Tr(W_s F X F W_t^*) + δ_{st} D⁻¹ Tr((Iₙ − F²) X)`.
-/

noncomputable section

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `ρ ∈ D(ℂⁿ)`: positive semidefinite with unit trace. -/
def IsState (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

open Classical in
/-- The eigenvalue vector `λ(ρ)` of a Hermitian matrix (value `0` on non-Hermitian input, which never
occurs below: it is only applied to states and differences of states). -/
def spec (ρ : Matrix ι ι ℂ) : ι → ℝ :=
  if h : ρ.IsHermitian then h.eigenvalues else 0

/-- Squared singular values of `X`: the eigenvalues of `X* X`. -/
def sqSing (X : Matrix ι κ ℂ) : κ → ℝ :=
  (isHermitian_conjTranspose_mul_self X).eigenvalues

/-- Trace norm `‖X‖₁ = Tr |X|`, the sum of the singular values. -/
def traceNorm (X : Matrix ι κ ℂ) : ℝ :=
  ∑ j, Real.sqrt (sqSing X j)

/-- Operator norm `‖X‖`, the largest singular value. -/
def opNorm (X : Matrix ι κ ℂ) : ℝ :=
  Real.sqrt (⨆ j, sqSing X j)

/-- Hilbert–Schmidt norm `‖X‖_HS = (Tr X* X)^{1/2}`. -/
def hsNorm (X : Matrix ι κ ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2)

/-- Normalized trace `τₙ(M) = n⁻¹ Tr M`. -/
def ntr {R : Type*} [Field R] (M : Matrix ι ι R) : R :=
  (Fintype.card ι : R)⁻¹ * M.trace

/-- Loewner order `A ⪯ B`. -/
def LoewnerLE (A B : Matrix ι ι ℂ) : Prop :=
  (B - A).PosSemidef

/-- Real matrices viewed as complex matrices. -/
def toC (M : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  M.map (fun x => (x : ℂ))

/-- Rényi entropy of a vector at order `p ∈ (0, ∞]` (natural logarithm, `0 log 0 = 0`, `0^p = 0`).
Orders `p ≤ 0` are never used. -/
def renyiVec (p : WithTop ℝ) (x : ι → ℝ) : ℝ :=
  match p with
  | ⊤ => -Real.log (⨆ i, x i)
  | (q : ℝ) =>
      if q = 1 then ∑ i, Real.negMulLog (x i)
      else (1 - q)⁻¹ * Real.log (∑ i, x i ^ q)

/-- Rényi entropy `H_p(ρ)` of a state, computed from its spectrum. -/
def renyi (p : WithTop ℝ) (ρ : Matrix ι ι ℂ) : ℝ :=
  renyiVec p (spec ρ)

/-- Minimum output entropy `H_min,p(Φ) = min_{ρ ∈ D(ℂⁿ)} H_p(Φ(ρ))` (over mixed inputs). -/
def Hmin (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (p : WithTop ℝ) : ℝ :=
  sInf ((fun ρ => renyi p (Φ ρ)) '' {ρ | IsState ρ})

/-- Sum of the `j` largest entries of `x` (`∑_{i ≤ j} x↓ᵢ`), for `j ≤ card ι`. -/
def topSum (x : ι → ℝ) (j : ℕ) : ℝ :=
  sSup ((fun s : Finset ι => ∑ i ∈ s, x i) '' {s | s.card = j})

/-- Majorization `x ≺ y`: `∑_{i ≤ j} x↓ᵢ ≤ ∑_{i ≤ j} y↓ᵢ` for all `j` and equal totals. -/
def Majorized (x y : ι → ℝ) : Prop :=
  (∀ j ≤ Fintype.card ι, topSum x j ≤ topSum y j) ∧ ∑ i, x i = ∑ i, y i

/-- Tensor power `x^{⊗r}` of a vector, indexed by `Fin r → ι`. -/
def vecPow (x : ι → ℝ) (r : ℕ) : (Fin r → ι) → ℝ :=
  fun f => ∏ b, x (f b)

/-- The binary entropy `h_b(t) = −t log t − (1 − t) log(1 − t)` (natural logarithm). -/
def hb (t : ℝ) : ℝ :=
  Real.binEntropy t

/-- The Choi matrix `∑_{ij} Φ(E_ij) ⊗ E_ij` of a map `Φ : M_ι → M_κ`. -/
def choi (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Matrix (κ × ι) (κ × ι) ℂ :=
  fun a b => Φ (Matrix.single a.2 b.2 1) a.1 b.1

/-- A quantum channel: a completely positive trace-preserving linear map. -/
def IsChannel (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Prop :=
  IsLinearMap ℂ Φ ∧ (choi Φ).PosSemidef ∧ ∀ X, (Φ X).trace = X.trace

/-- `Φ^{⊗2}` applied to a matrix on `ℂ^ι ⊗ ℂ^ι` (for a linear `Φ`):
`(Φ ⊗ Φ)(X) = ∑ X_{(i,i'),(j,j')} Φ(E_ij) ⊗ Φ(E_i'j')`. -/
def tensorSq (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (X : Matrix (ι × ι) (ι × ι) ℂ) :
    Matrix (κ × κ) (κ × κ) ℂ :=
  fun a b => ∑ i : ι × ι, ∑ j : ι × ι,
    X i j * Φ (Matrix.single i.1 j.1 1) a.1 b.1 * Φ (Matrix.single i.2 j.2 1) a.2 b.2

/-- The standard Bell state `Ωₙ = |Ωₙ⟩⟨Ωₙ|`, `|Ωₙ⟩ = n^{-1/2} ∑_j |j, j⟩`. -/
def bell (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  fun a b => if a.1 = a.2 ∧ b.1 = b.2 then ((Fintype.card ι : ℂ))⁻¹ else 0

/-- `Δ_p(Φ; Ωₙ) = 2 H_min,p(Φ) − H_p(Φ^{⊗2}(Ωₙ))`, Eq. (1). -/
def gap (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) (p : WithTop ℝ) : ℝ :=
  2 * Hmin Φ p - renyi p (tensorSq Φ (bell ι))

/-- The channel form (2): for branch matrices `W : κ → M_n(ℝ)` (`D = card κ`) and a filter
`F ∈ M_n(ℝ)`, `[Φ_F(X)]_{st} = D⁻¹ Tr(W_s F X F W_tᵀ) + δ_{st} D⁻¹ Tr((Iₙ − F²) X)`. -/
def chanForm (W : κ → Matrix ι ι ℝ) (F : Matrix ι ι ℝ) (X : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  fun s t =>
    ((Fintype.card κ : ℂ))⁻¹ * (toC (W s) * toC F * X * toC F * (toC (W t))ᴴ).trace
      + if s = t then ((Fintype.card κ : ℂ))⁻¹ * ((1 - toC F * toC F) * X).trace else 0

/-- A real algebraic complex number: zero imaginary part and algebraic real part. -/
def IsRealAlg (z : ℂ) : Prop :=
  z.im = 0 ∧ IsAlgebraic ℚ z.re

/-- A map `M_ι → M_κ` has real algebraic entries: every coefficient `[Φ(E_ij)]_{st}` is real
algebraic. -/
def HasRealAlgEntries (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Prop :=
  ∀ a b, IsRealAlg (choi Φ a b)

end

end RenyiGapFreeGirth


