-- Prove2me | Definitions.hex_54.hex_8d.Def_QNonlinSingle_Basic
-- name    : QNonlinSingle_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:35:10.986158+00:00
-- url     : https://prove2.me/theorems/548da8da-74bc-578d-b051-c0ec097b824b
-- title:
--   States, observables, permutation operators, κ_k, ζ_k, ξ^O_k, g(O) and 𝔅
-- statement:
--   A $d$-dimensional system has basis $\{|b\rangle\}_{b=0}^{d-1}$, written `Fin d`; the paper's $n$-qubit system is $d=2^n$.
--
--   - `IsDensity ρ`: $\rho\succeq0$ and $\operatorname{tr}\rho=1$ ($\rho\in\mathcal D(\mathcal H)$). `opNorm O` $=\|O\|$, the operator norm (largest singular value).
--   - `moment ρ k` $=p_k=\operatorname{tr}(\rho^k)$ and `obsMoment O ρ k` $=\operatorname{tr}(O\rho^k)$ (real parts; both are real for Hermitian $O,\rho$).
--   - `traceless O` $=O_0=O-\operatorname{tr}(O)\mathbb 1/d$; `frakB O` $=\mathfrak B=\max\{\operatorname{tr}(O_0^2),1\}$.
--   - `gFun O` $=g(O)$ of (S47): $\operatorname{tr}(O)^2$ if $O\succeq0$, else $\operatorname{tr}(O^2)$ (used only when $O\succeq0$ or $\operatorname{tr}O=0$; both formulas agree on $O=0$).
--   - `kappa d k` $=\kappa_k=\binom{k+d-1}{k}$.
--   - `tensorProd A` $=A_1\otimes\cdots\otimes A_m$ on $(\mathbb C^d)^{\otimes m}$ (index $i:\{1..m\}\to[d]$); `permOp π` $=R_\pi$ with $R_\pi|\varphi_1\rangle\otimes\cdots\otimes|\varphi_m\rangle=|\varphi_{\pi^{-1}(1)}\rangle\otimes\cdots\otimes|\varphi_{\pi^{-1}(m)}\rangle$ (S1), i.e. $R_\pi|j\rangle=|j\circ\pi^{-1}\rangle$; `permTrace A π` $=\operatorname{tr}[(A_1\otimes\cdots\otimes A_m)R_\pi]$.
--   - `zeta ρ k` $=\zeta_k=\frac1{k!}\sum_{\pi\in S_k}\operatorname{tr}(\rho^{\otimes k}R_\pi)$ (2); `xi ρ O k` $=\xi^O_k=\frac1{(k+1)!}\sum_{\pi\in S_{k+1}}\operatorname{tr}[(\rho^{\otimes k}\otimes O)R_\pi]$ (5), (S44) (real parts; both are real). `rhoThenObs`, `rhoThenObs2` list the factors $\rho,\dots,\rho,O$ and $\rho,\dots,\rho,O,O$.
-- source:
--   arXiv:2605.09958v2, SM Sec. S1 p. 2 (PDF 12) (S1), (S4); main text Eqs. (2), (5), p. 2; Theorem 1, p. 3 (O₀, 𝔅); SM (S44), (S47), p. 10 (PDF 20)

import Mathlib

open scoped Matrix.Norms.L2Operator ComplexOrder
open Matrix

noncomputable section

namespace QNonlinSingle

/-! States, observables, permutation operators and the symmetrized traces `ζ_k`, `ξ^O_k`
(arXiv:2605.09958v2, SM Sec. S1 p. 2 and Eqs. (2), (5), (S44), (S47)). A `d`-dimensional
system has basis `Fin d`; the paper's `n`-qubit system is `d = 2 ^ n`. -/

/-- `ρ ∈ D(H)`: a density operator (positive semidefinite, trace one). -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The operator norm `‖A‖` (largest singular value) of a square matrix. -/
def opNorm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) : ℝ := ‖A‖

/-- The state moment `p_k = tr(ρ^k)` (real part; it is real for Hermitian `ρ`). -/
def moment {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (k : ℕ) : ℝ :=
  (ρ ^ k).trace.re

/-- `tr(O ρ^k)` (real part; it is real for Hermitian `O`, `ρ`). -/
def obsMoment {ι : Type*} [Fintype ι] [DecidableEq ι] (O ρ : Matrix ι ι ℂ) (k : ℕ) : ℝ :=
  (O * ρ ^ k).trace.re

/-- The traceless part `O₀ = O − tr(O) 𝟙 / d`. -/
def traceless {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  O - (O.trace / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ)

/-- `𝔅 = max{tr(O₀²), 1}` (main text p. 3). -/
def frakB {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  max ((traceless O * traceless O).trace.re) 1

open Classical in
/-- `g(O)` of Eq. (S47): `tr(O)²` when `O ≥ 0` and `tr(O²)` when `tr(O) = 0`
(the two agree on `O = 0`, the only operator with both properties); it is only used for
operators with one of the two properties. -/
def gFun {d : ℕ} (O : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  if O.PosSemidef then (O.trace.re) ^ 2 else (O * O).trace.re

/-- `κ_k = binom(k+d−1, k)`, the dimension of the symmetric subspace of `(ℂ^d)^{⊗k}`. -/
def kappa (d k : ℕ) : ℝ := ((k + d - 1).choose k : ℝ)

/-- The tensor product `A₁ ⊗ ⋯ ⊗ A_m` as a matrix on `ι^m`. -/
def tensorProd {ι : Type*} {m : ℕ} (A : Fin m → Matrix ι ι ℂ) :
    Matrix (Fin m → ι) (Fin m → ι) ℂ :=
  fun i j => ∏ l, A l (i l) (j l)

/-- The permutation operator `R_π` of (S1): `R_π |φ₁⟩⊗⋯⊗|φ_m⟩ = |φ_{π⁻¹(1)}⟩⊗⋯⊗|φ_{π⁻¹(m)}⟩`,
so on basis vectors `R_π |j⟩ = |j ∘ π⁻¹⟩`. -/
def permOp {ι : Type*} [DecidableEq ι] {m : ℕ} (π : Equiv.Perm (Fin m)) :
    Matrix (Fin m → ι) (Fin m → ι) ℂ :=
  fun i j => if i = j ∘ π.symm then 1 else 0

/-- `tr[(A₁ ⊗ ⋯ ⊗ A_m) R_π]`. -/
def permTrace {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ} (A : Fin m → Matrix ι ι ℂ)
    (π : Equiv.Perm (Fin m)) : ℂ :=
  (tensorProd A * permOp π).trace

/-- `ζ_k = (1/k!) Σ_{π ∈ S_k} tr(ρ^{⊗k} R_π)` (Eq. (2)); real part (it is real). -/
def zeta {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) (k : ℕ) : ℝ :=
  ((k.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin k), permTrace (fun _ => ρ) π).re

/-- The factor list `ρ, …, ρ, O` (`k` copies of `ρ`, then `O`) of `ρ^{⊗k} ⊗ O`. -/
def rhoThenObs {ι : Type*} {k : ℕ} (ρ O : Matrix ι ι ℂ) : Fin (k + 1) → Matrix ι ι ℂ :=
  fun l => if (l : ℕ) < k then ρ else O

/-- The factor list of `ρ^{⊗k} ⊗ O^{⊗2}` (`k` copies of `ρ`, then two of `O`). -/
def rhoThenObs2 {ι : Type*} {k : ℕ} (ρ O : Matrix ι ι ℂ) : Fin (k + 2) → Matrix ι ι ℂ :=
  fun l => if (l : ℕ) < k then ρ else O

/-- `ξ^O_k = (1/(k+1)!) Σ_{π ∈ S_{k+1}} tr[(ρ^{⊗k} ⊗ O) R_π]` (Eqs. (5), (S44)); real part. -/
def xi {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ O : Matrix ι ι ℂ) (k : ℕ) : ℝ :=
  (((k + 1).factorial : ℂ)⁻¹ *
    ∑ π : Equiv.Perm (Fin (k + 1)), permTrace (rhoThenObs (k := k) ρ O) π).re

end QNonlinSingle


