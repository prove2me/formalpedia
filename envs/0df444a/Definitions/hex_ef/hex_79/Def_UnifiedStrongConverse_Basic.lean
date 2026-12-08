-- Prove2me | Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic
-- name    : UnifiedStrongConverse_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:32.269224+00:00
-- url     : https://prove2.me/theorems/ef79d098-5c77-5b08-ba9f-5cd9fb782ebe
-- title:
--   Partial traces, cq states, matrix powers and logarithms, entropies, information variance, Rényi (7), quasi (105) and hockey-stick (9) divergences
-- statement:
--   Finite-dimensional systems are finite types; operators on $A$ are complex matrices indexed by $A$; a bipartite operator on $AB$ is indexed by $A\times B$ ($A$ first), and $X\otimes Y$ is the Kronecker product. All logarithms are natural (p. 3).
--
--   * $\mathrm{Tr}_A$, $\mathrm{Tr}_B$: partial traces. A probability vector is nonnegative with sum one. The cq state $\sum_xP(x)|x\rangle\langle x|\otimes\tau_x$ (28); the product $\rho_1\otimes\cdots\otimes\rho_n$ on $A^n$.
--   * Matrix functions by the continuous functional calculus of a Hermitian matrix: `spow X p` is $x^p$ on nonzero eigenvalues and $0$ on the kernel; $X^+$ is the positive part (p. 4); $P\{X\ge0\}$ the spectral projector onto the nonnegative eigenvalues (p. 3). The published `mlog` is the logarithm on the support ($0$ on the kernel).
--   * $H(\rho)=-\mathrm{Tr}\,\rho\log\rho$; $I(A;B)=H(A)+H(B)-H(AB)$ (1); $I(A\rangle B)=H(B)-H(AB)$ (2); $S(\rho\|\sigma)=\mathrm{Tr}\,\rho(\log\rho-\log\sigma)$ and $\mathrm{Tr}\,\rho(\log\rho-\log\sigma)^2$; the information variance $\mathrm{Tr}\,\rho(\log\rho-\log\sigma)^2-[\mathrm{Tr}\,\rho(\log\rho-\log\sigma)]^2$, with the brackets of (62) ($\sigma=\rho_A\otimes\rho_B$) and (97) ($\sigma=1\otimes\rho_B$).
--   * Rényi divergence (7): $D_\lambda(\rho\|\sigma)=\frac1{\lambda-1}\log\mathrm{Tr}\,\rho^\lambda\sigma^{1-\lambda}$ for $\rho,\sigma\ge0$, valued in $[-\infty,+\infty]$: $+\infty$ if $\lambda>1$ and $\ker\sigma\not\subseteq\ker\rho$; if the trace vanishes, $+\infty$ for $\lambda<1$ and $-\infty$ for $\lambda>1$. The value at $\lambda=1$ (outside (7)'s range) is never used.
--   * $\lambda$-quasi relative entropy (105): $\mathrm{sign}(\lambda-1)\,\mathrm{Tr}\,\rho^\lambda\sigma^{1-\lambda}$. Hockey-stick divergence (9): $\mathrm{Tr}(\rho-\gamma\sigma)^+$.
--   * $f$ is operator monotone on $(0,\infty)$ if $A\le B$ implies $f(A)\le f(B)$ for positive definite matrices of every size.
--
--   **Formalization Note.** Powers are taken on the support (the paper leaves support conventions implicit); for exponents $p\neq0$ this agrees with the published `mpow`. With $\log0=0$ on kernels, every use of $S$, the second moment and the variance either has $\ker\sigma\subseteq\ker\rho$ automatically (cq states against $\rho_A\otimes\rho_B$, states against $1\otimes\rho_B$) or assumes it.
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Sec. I (notation), p. 3, Eqs. (1)-(2); Sec. II, Eqs. (7)-(9), p. 4; Eq. (28), p. 6; Eqs. (62), (97); Eq. (105), p. 15

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi
open scoped ComplexOrder Kronecker

noncomputable section

open Classical

namespace UnifiedStrongConverse

/-!
# Finite quantum systems, entropies and divergences

Sharma–Warsi, *On the strong converses for the quantum channel capacity theorems*,
arXiv:1205.1712v3, Sec. I (notation, p. 3), Sec. II (Eqs. (7), (9), p. 4), Eq. (105) (p. 15).

The published substrate `RegChannelRenyi` supplies density matrices (`IsDensity`: positive
semidefinite, trace one), CPTP maps (`IsCPTP`: completely positive and trace preserving linear
maps `MatrixMap a b ℂ`), the map `idTensor r E = id_R ⊗ E`, the tensor power of a map
(`tensorPow E n`, on the index type `Fin n → a`), the real power `mpow X p = cfc (x ↦ x ^ p) X`,
the logarithm `mlog X = cfc Real.log X`, the spectral projection `specProj S X` and the support
inclusion `SuppLE ρ σ` (`ker σ ⊆ ker ρ`).

A system is a finite type `a` (Hilbert space `ℂ^a`); a bipartite operator on `AB` is a
`Matrix (a × b) (a × b) ℂ`, first factor `A`; `X ⊗ₖ Y` is the Kronecker (tensor) product.
All logarithms are natural (p. 3).  With Mathlib's `Real.log 0 = 0`, `mlog` is the logarithm on
the support, `0` on the kernel; every statement using it either has the support inclusion
automatically (cq states, `ρ_AB` against `ρ_A ⊗ ρ_B` or `1 ⊗ ρ_B`) or assumes it.
-/

variable {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]

/-- Partial trace over the first factor, `Tr_A : L(A ⊗ B) → L(B)`. -/
def ptrA (ρ : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  Matrix.of fun j j' => ∑ i : a, ρ (i, j) (i, j')

/-- Partial trace over the second factor, `Tr_B : L(A ⊗ B) → L(A)`. -/
def ptrB (ρ : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  Matrix.of fun i i' => ∑ j : b, ρ (i, j) (i', j)

/-- A probability vector on a finite set. -/
def IsProbVec (P : a → ℝ) : Prop :=
  (∀ x, 0 ≤ P x) ∧ ∑ x, P x = 1

/-- The cq state `Σ_x P(x) |x⟩⟨x| ⊗ τ_x` on `X ⊗ B` (Eq. (28)). -/
def cqState (P : a → ℝ) (τ : a → Matrix b b ℂ) : Matrix (a × b) (a × b) ℂ :=
  ∑ x, ((P x : ℝ) : ℂ) • (Matrix.single x x (1 : ℂ) ⊗ₖ τ x)

/-- The `n`-fold tensor product `ρ_1 ⊗ ⋯ ⊗ ρ_n` of matrices on `a`, on the index type `Fin n → a`
(`(⊗_i ρ_i)_{u,v} = ∏_i (ρ_i)_{u_i, v_i}`). -/
def prodState {n : ℕ} (ρ : Fin n → Matrix a a ℂ) : Matrix (Fin n → a) (Fin n → a) ℂ :=
  Matrix.of fun u v => ∏ i, ρ i (u i) (v i)

/-- Power on the support: `x ↦ x ^ p` on nonzero eigenvalues, `0` on the kernel (also for
`p = 0`, so `X ^ 0` is the support projection). For `p ≠ 0` it equals `mpow X p`. -/
def spow (X : Matrix d d ℂ) (p : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ => if x = 0 then 0 else x ^ p) X

/-- Positive part `X⁺` of a Hermitian matrix (Jordan decomposition `X = X⁺ − X⁻`, p. 4). -/
def posPart (X : Matrix d d ℂ) : Matrix d d ℂ :=
  cfc (fun x : ℝ => max x 0) X

/-- The projector `P{X ≥ 0}` onto the eigenspaces of the Hermitian `X` with nonnegative
eigenvalues (p. 3; `P{ρ − σ ≥ 0}` is `projNonneg (ρ - σ)`). -/
def projNonneg (X : Matrix d d ℂ) : Matrix d d ℂ :=
  specProj (Set.Ici 0) X

/-- Von Neumann entropy `H(ρ) = −Tr ρ log ρ` (natural logarithm). -/
def vnEntropy (ρ : Matrix d d ℂ) : ℝ :=
  -(ρ * mlog ρ).trace.re

/-- Quantum mutual information `I(A;B)_ρ = H(A) + H(B) − H(AB)` (Eq. (1)). -/
def mutualInfo (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  vnEntropy (ptrB ρ) + vnEntropy (ptrA ρ) - vnEntropy ρ

/-- Coherent information `I(A⟩B)_ρ = H(B) − H(AB)` (Eq. (2)). -/
def coherentInfo (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  vnEntropy (ptrA ρ) - vnEntropy ρ

/-- The relative-entropy expression `S(ρ‖σ) = Tr ρ (log ρ − log σ)` (real valued; used with
`ker σ ⊆ ker ρ`, where it is the relative entropy). -/
def relEntR (ρ σ : Matrix d d ℂ) : ℝ :=
  (ρ * (mlog ρ - mlog σ)).trace.re

/-- Second moment `Tr ρ (log ρ − log σ)^2`. -/
def relEntSecond (ρ σ : Matrix d d ℂ) : ℝ :=
  (ρ * ((mlog ρ - mlog σ) * (mlog ρ - mlog σ))).trace.re

/-- Information variance `Tr ρ (log ρ − log σ)^2 − [Tr ρ (log ρ − log σ)]^2` (the bracket of
Eqs. (62) and (97), without the maximization). -/
def infoVar (ρ σ : Matrix d d ℂ) : ℝ :=
  relEntSecond ρ σ - relEntR ρ σ ^ 2

/-- The trace functional `Tr ρ^λ σ^{1−λ}` of the Rényi divergence (7), powers on the support. -/
def renyiTrace (l : ℝ) (ρ σ : Matrix d d ℂ) : ℝ :=
  (spow ρ l * spow σ (1 - l)).trace.re

/-- Rényi divergence of order `λ` (Eq. (7)), `D_λ(ρ‖σ) = (λ − 1)^{-1} log Tr ρ^λ σ^{1−λ}`, for
`ρ, σ ≥ 0` (σ need not be normalized), with values in `[−∞, +∞]`:
* `λ > 1` and `ker σ ⊄ ker ρ`: `+∞`;
* the trace vanishes: `+∞` for `λ < 1` (`log 0 = −∞`, divided by `λ − 1 < 0`), `−∞` for `λ > 1`;
* otherwise the real value.
The paper's range is `λ ∈ [0, 2] \ {1}`; the value at `λ = 1` (the limit, p. 4) is never used. -/
def renyiPetz (l : ℝ) (ρ σ : Matrix d d ℂ) : EReal :=
  if 1 < l ∧ ¬ SuppLE ρ σ then ⊤
  else if renyiTrace l ρ σ = 0 then (if l < 1 then ⊤ else ⊥)
  else ((Real.log (renyiTrace l ρ σ) / (l - 1) : ℝ) : EReal)

/-- λ-quasi relative entropy (Eq. (105)), `D^quasi_λ(ρ‖σ) = sign(λ − 1) Tr ρ^λ σ^{1−λ}`. -/
def quasiRelEnt (l : ℝ) (ρ σ : Matrix d d ℂ) : ℝ :=
  Real.sign (l - 1) * renyiTrace l ρ σ

/-- Non-commutative hockey-stick divergence (Eq. (9)), `D(ρ‖σ) = Tr(ρ − γσ)⁺`, `γ ≥ 1`. -/
def hockeyStick (γ : ℝ) (ρ σ : Matrix d d ℂ) : ℝ :=
  (posPart (ρ - (γ : ℂ) • σ)).trace.re

/-- The bracket of Eq. (62): `Tr ρ[log ρ^{AB} − log(ρ^A ⊗ ρ^B)]^2 − [I(A;B)_ρ]^2`, the information
variance of `ρ^{AB}` against `ρ^A ⊗ ρ^B`. -/
def mutualVar (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  infoVar ρ (ptrB ρ ⊗ₖ ptrA ρ)

/-- The bracket of Eq. (97): `Tr ρ[log ρ^{AB} − log(1 ⊗ ρ^B)]^2 − [I(A⟩B)_ρ]^2`, the information
variance of `ρ^{AB}` against `1_A ⊗ ρ^B`. -/
def cohVar (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  infoVar ρ ((1 : Matrix a a ℂ) ⊗ₖ ptrA ρ)

/-- `f` is operator monotone on `(0, ∞)`: for every finite system and positive definite
`A ≤ B`, `f(A) ≤ f(B)` (matrix functions by the continuous functional calculus). -/
def IsOperatorMonotonePos (f : ℝ → ℝ) : Prop :=
  ∀ (e : Type) [Fintype e] [DecidableEq e] (A B : Matrix e e ℂ), A.PosDef → B.PosDef →
    (B - A).PosSemidef → (cfc f B - cfc f A).PosSemidef

end UnifiedStrongConverse


