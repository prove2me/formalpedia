-- Prove2me | Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
-- name    : RenyiCMI_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:37:56.273498+00:00
-- url     : https://prove2.me/theorems/3d33aeba-6a5e-57db-952c-04e175c129f2
-- title:
--   Operators, marginals, entropies, Rényi divergences and local channels (Section 3; Eqs. (1.1), (1.7), (1.8), (2.4), (3.1), (8.21))
-- statement:
--   The finite-dimensional objects of Section 3 (pp. 5-7) and Eqs. (1.1), (1.7)-(1.8), (2.4), (3.1), (8.21).
--
--   - **Generalized-inverse functional calculus** (p. 6): for a positive semidefinite $X=\sum_i x_i|i\rangle\langle i|$, $X^p=\sum_{x_i\ne0}x_i^p|i\rangle\langle i|$ for every real $p$ (so $X^0$ is the projection onto $\operatorname{supp}X$ and $X^{-1}$ the generalized inverse); $\log X=\sum_{x_i>0}\log(x_i)|i\rangle\langle i|$ (natural logarithm); $\exp X=\sum_i e^{x_i}|i\rangle\langle i|$.
--   - **Supports**: $\operatorname{supp}X\subseteq\operatorname{supp}Y$ as containment of ranges.
--   - **Implicit identities** (p. 6, p. 8): $I_A\otimes\theta_{BC}$, $I_B\otimes\tau_{AC}$, $I_{AB}\otimes\omega_C$ on $H_A\otimes H_B\otimes H_C$.
--   - **Marginals** $\rho_{AC},\rho_{BC},\rho_C,\rho_A,\rho_B$ (partial traces).
--   - **Conditional mutual information** (1.1): $I(A;B|C)_\rho=H(AC)_\rho+H(BC)_\rho-H(C)_\rho-H(ABC)_\rho$, $H(X)=-\operatorname{Tr}X\log X$.
--   - **Petz–Rényi relative entropy** (1.8): $D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\big([\operatorname{Tr}\rho]^{-1}\operatorname{Tr}\rho^\alpha\sigma^{1-\alpha}\big)$ if $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ or ($\alpha<1$ and $\rho\not\perp\sigma$), else $+\infty$; **sandwiched** (2.4): the same with $\operatorname{Tr}(\sigma^{\frac{1-\alpha}{2\alpha}}\rho\,\sigma^{\frac{1-\alpha}{2\alpha}})^\alpha$. Values in $[-\infty,+\infty]$, $\log0=-\infty$.
--   - **Local maps**: $N\otimes\mathrm{id}$, $\mathrm{id}\otimes R$ and $\mathrm{id}_A\otimes M\otimes\mathrm{id}_C$ (linear extension).
--   - **Trace norm** $\|X\|_1=\operatorname{Tr}\sqrt{X^\dagger X}$ (3.1) and **binary entropy** $h_2(x)=-x\log x-(1-x)\log(1-x)$ (8.21).
--
--   **Formalization Note** States are the published `WildeQIT.IsDensityOperator`, partial traces the published `WildeQIT.partialTraceLeft/Right`, CPTP maps and $D$ (1.7) the published `MomentPolytopes.QuantumFunctionals` definitions. $D_\alpha$, $\tilde D_\alpha$ are `EReal`-valued; $\rho\not\perp\sigma$ is $\rho\sigma\ne0$.
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Sections 3-8 and Appendices A-F (see the module header)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy

/-!
# Operators, marginals, entropies and channels (Section 3)

M. Berta, K. P. Seshadreesan, M. M. Wilde, *Rényi generalizations of the conditional quantum
mutual information*, arXiv:1403.6102v6, Section 3 (pp. 5-7), Eqs. (1.1), (1.7), (1.8), (2.4),
(3.1), (8.21).

Finite-dimensional systems are finite types; an operator on `H_X` is a `Matrix X X ℂ`; a
tripartite operator lives on `A × B × C = A × (B × C)` (Mathlib's Kronecker layout).

* `gpow X p`: the spectral power with the paper's generalized-inverse convention (p. 6):
  `f(X) = Σ_i f(x_i)|i⟩⟨i|` with `f(x) = x^p` for `x ≠ 0` and `f(0) = 0`, for **every** real `p`,
  so `X^0` is the support projection and `X^{-1}` the generalized inverse.
* `mlog X = Σ_{x_i > 0} log(x_i)|i⟩⟨i|` (`Real.log 0 = 0`, natural logarithm), `mexp`.
* `suppLE X Y`: `supp X ⊆ supp Y` (ranges; for Hermitian operators the range is the support).
* `idT Z X = I_Z ⊗ X` and the implicit identities `onAC`, `onBC`, `onC` on `A × B × C`
  (p. 6: "an identity operator is implicit when not written").
* Marginals `ρ_AC`, `ρ_BC`, `ρ_C`, `ρ_A`, `ρ_B` (partial traces, published
  `WildeQIT.partialTraceLeft/Right`).
* von Neumann entropy (natural log) and `I(A;B|C)_ρ` (1.1).
* Petz–Rényi `D_α` (1.8) and sandwiched `D̃_α` (2.4) with the `+∞` off-support rule, valued in
  `EReal`; `elog` is the logarithm with `log 0 = −∞`.
* Local channels: `chanFirst N` acts as `N ⊗ id` on the first factor, `chanSecond R` as
  `id ⊗ R` on the second factor, `chanMid M` as `id_A ⊗ M ⊗ id_C` on `A × B × C`.
* Trace norm `‖X‖₁ = Tr √(X†X)` (3.1) and binary entropy `h₂` (8.21).

Density operators are the published `WildeQIT.IsDensityOperator` (PSD, trace one); CPTP maps
are the published `MomentPolytopes.QuantumFunctionals.IsCPTP`; the relative entropy `D` (1.7)
is the published `MomentPolytopes.QuantumFunctionals.relEntropy` (equal to (1.7) on states).
-/

noncomputable section

namespace RenyiCMI

open Matrix Classical
open scoped Kronecker ComplexOrder

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- Spectral power with the generalized-inverse convention of Section 3 (p. 6):
`X^p = Σ_{x_i ≠ 0} x_i^p |i⟩⟨i|` for every real `p` (so `X^0` is the projection onto `supp X`
and negative powers are generalized inverses). Applied only to positive semidefinite `X`. -/
def gpow {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) (p : ℝ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => if x = 0 then 0 else x ^ p) X

/-- Support logarithm `log X = Σ_{x_i > 0} log(x_i)|i⟩⟨i|` (p. 6), natural logarithm; the
kernel is sent to `0` (`Real.log 0 = 0`). -/
def mlog {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc Real.log X

/-- Matrix exponential of a Hermitian operator, `exp X = Σ_i exp(x_i)|i⟩⟨i|` (p. 6). -/
def mexp {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : Matrix n n ℂ :=
  cfc Real.exp X

/-- Support containment `supp X ⊆ supp Y`, as containment of ranges (for Hermitian operators the
range is the support). -/
def suppLE {n : Type} [Fintype n] (X Y : Matrix n n ℂ) : Prop :=
  LinearMap.range X.mulVecLin ≤ LinearMap.range Y.mulVecLin

/-- `I_Z ⊗ X` on `Z × Y`. -/
def idT (Z : Type) [Fintype Z] [DecidableEq Z] {Y : Type} (X : Matrix Y Y ℂ) :
    Matrix (Z × Y) (Z × Y) ℂ :=
  (1 : Matrix Z Z ℂ) ⊗ₖ X

/-- `I_A ⊗ θ_BC` on `A × B × C`. -/
def onBC (A : Type) [Fintype A] [DecidableEq A] (θ : Matrix (B × C) (B × C) ℂ) :
    Matrix (A × B × C) (A × B × C) ℂ :=
  idT A θ

/-- `I_AB ⊗ ω_C` on `A × B × C`. -/
def onC (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ω : Matrix C C ℂ) : Matrix (A × B × C) (A × B × C) ℂ :=
  idT A (idT B ω)

/-- `I_B ⊗ τ_AC` on `A × B × C` (the `B` factor sits in the middle). -/
def onAC (B : Type) [DecidableEq B] (τ : Matrix (A × C) (A × C) ℂ) :
    Matrix (A × B × C) (A × B × C) ℂ :=
  Matrix.of fun x y => if x.2.1 = y.2.1 then τ (x.1, x.2.2) (y.1, y.2.2) else 0

/-- Regrouping `A × B × C ≃ B × A × C`. -/
def swapAB (A B C : Type) : A × B × C ≃ B × A × C where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun y := (y.2.1, y.1, y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- `ρ_BC = Tr_A ρ_ABC`; applied to any operator on `A × B × C` it is the partial trace `Tr_A`. -/
def margBC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (B × C) (B × C) ℂ :=
  WildeQIT.partialTraceLeft ρ

/-- `ρ_C = Tr_AB ρ_ABC`. -/
def margC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix C C ℂ :=
  WildeQIT.partialTraceLeft (margBC ρ)

/-- `ρ_AC = Tr_B ρ_ABC`. -/
def margAC (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × C) (A × C) ℂ :=
  WildeQIT.partialTraceLeft (ρ.reindex (swapAB A B C) (swapAB A B C))

/-- `ρ_A = Tr_BC ρ_ABC`. -/
def margA (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix A A ℂ :=
  WildeQIT.partialTraceRight ρ

/-- `ρ_B = Tr_AC ρ_ABC`. -/
def margB (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix B B ℂ :=
  WildeQIT.partialTraceRight (margBC ρ)

/-- von Neumann entropy `H(X) = −Tr X log X` (natural logarithm, `0 log 0 = 0`). -/
def vnEntropy {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : ℝ :=
  -((X * mlog X).trace.re)

/-- Conditional mutual information (1.1): `I(A;B|C)_ρ = H(AC) + H(BC) − H(C) − H(ABC)`,
natural logarithm. -/
def cmi (ρ : Matrix (A × B × C) (A × B × C) ℂ) : ℝ :=
  vnEntropy (margAC ρ) + vnEntropy (margBC ρ) - vnEntropy (margC ρ) - vnEntropy ρ

/-- Extended logarithm: `log x` for `x > 0` and `−∞` for `x ≤ 0` (so `log 0 = −∞`; only
nonnegative arguments occur). -/
def elog (x : ℝ) : EReal :=
  if 0 < x then ((Real.log x : ℝ) : EReal) else ⊥

/-- Petz–Rényi relative entropy (1.8), `α ∈ [0,1) ∪ (1,∞)`:
`D_α(ρ‖σ) = (α−1)⁻¹ log([Tr ρ]⁻¹ Tr ρ^α σ^{1−α})` if `supp ρ ⊆ supp σ` or (`α < 1` and
`ρ ̸⊥ σ`, i.e. `ρσ ≠ 0`), and `+∞` otherwise. Powers use the generalized inverse. -/
def petzRenyi {n : Type} [Fintype n] [DecidableEq n] (α : ℝ) (ρ σ : Matrix n n ℂ) : EReal :=
  if suppLE ρ σ ∨ (α < 1 ∧ ρ * σ ≠ 0) then
    (((α - 1)⁻¹ : ℝ) : EReal) * elog ((ρ.trace.re)⁻¹ * (gpow ρ α * gpow σ (1 - α)).trace.re)
  else ⊤

/-- Sandwiched Rényi relative entropy (2.4), `α ∈ (0,1) ∪ (1,∞)`:
`D̃_α(ρ‖σ) = (α−1)⁻¹ log([Tr ρ]⁻¹ Tr (σ^{(1−α)/2α} ρ σ^{(1−α)/2α})^α)` if `supp ρ ⊆ supp σ` or
(`α < 1` and `ρσ ≠ 0`), and `+∞` otherwise. -/
def sandRenyi {n : Type} [Fintype n] [DecidableEq n] (α : ℝ) (ρ σ : Matrix n n ℂ) : EReal :=
  if suppLE ρ σ ∨ (α < 1 ∧ ρ * σ ≠ 0) then
    (((α - 1)⁻¹ : ℝ) : EReal) *
      elog ((ρ.trace.re)⁻¹ *
        (gpow (gpow σ ((1 - α) / (2 * α)) * ρ * gpow σ ((1 - α) / (2 * α))) α).trace.re)
  else ⊤

/-- A linear map `N : B(H_X) → B(H_X')` acting on the first factor of `X × Y`: `(N ⊗ id_Y)(ρ)`,
the linear extension `Σ ρ_{(x,y),(x₂,y₂)} N(|x⟩⟨x₂|) ⊗ |y⟩⟨y₂|`. -/
def chanFirst {X X' Y : Type} [Fintype X] [DecidableEq X]
    (N : Matrix X X ℂ →ₗ[ℂ] Matrix X' X' ℂ) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    Matrix (X' × Y) (X' × Y) ℂ :=
  Matrix.of fun p q => ∑ x, ∑ x₂, ρ (x, p.2) (x₂, q.2) * N (Matrix.single x x₂ 1) p.1 q.1

/-- A linear map `R : B(H_Y) → B(H_Y')` acting on the second factor of `X × Y`:
`(id_X ⊗ R)(ρ)`. -/
def chanSecond {X Y Y' : Type} [Fintype Y] [DecidableEq Y]
    (R : Matrix Y Y ℂ →ₗ[ℂ] Matrix Y' Y' ℂ) (ρ : Matrix (X × Y) (X × Y) ℂ) :
    Matrix (X × Y') (X × Y') ℂ :=
  Matrix.of fun p q => ∑ y, ∑ y₂, ρ (p.1, y) (q.1, y₂) * R (Matrix.single y y₂ 1) p.2 q.2

/-- A linear map `M : B(H_B) → B(H_B')` acting on the middle factor of `A × B × C`:
`(id_A ⊗ M ⊗ id_C)(ρ)`. -/
def chanMid {B' : Type} (M : Matrix B B ℂ →ₗ[ℂ] Matrix B' B' ℂ)
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) : Matrix (A × B' × C) (A × B' × C) ℂ :=
  Matrix.of fun p q => ∑ b, ∑ b₂,
    ρ (p.1, b, p.2.2) (q.1, b₂, q.2.2) * M (Matrix.single b b₂ 1) p.2.1 q.2.1

/-- Trace norm `‖X‖₁ = Tr √(X†X)` (3.1) with `α = 1`. -/
def traceNorm {n : Type} [Fintype n] [DecidableEq n] (X : Matrix n n ℂ) : ℝ :=
  (gpow (Xᴴ * X) (1 / 2)).trace.re

/-- Binary entropy (8.21), natural logarithm: `h₂(x) = −x log x − (1−x) log(1−x)`
(`h₂(0) = h₂(1) = 0`). -/
def h2 (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

end RenyiCMI


