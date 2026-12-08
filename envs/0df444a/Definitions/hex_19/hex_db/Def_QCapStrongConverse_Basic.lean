-- Prove2me | Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
-- name    : QCapStrongConverse_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:03:39.551279+00:00
-- url     : https://prove2.me/theorems/19dbcdfe-ba7a-5a84-b7c4-3a8619b5ec61
-- title:
--   Density operators, generalized matrix powers, entropies, relative entropy, sandwiched Rényi divergence and optimized conditional Rényi entropy (bits)
-- statement:
--   Finite-dimensional systems are finite types and operators are complex square matrices; bipartite operators on $AB$ are indexed by `A × B`.
--
--   * A **density operator** is positive semidefinite with trace one; $\sigma>0$ (`IsPosDefDensity`) means positive definite with trace one; a **pure state** is $|v\rangle\langle v|$ for a unit vector $v$; $\mathrm{supp}\,A$ is the range of $A$.
--   * Matrix functions use the continuous functional calculus. `gpow A t` is the **generalized power**: $x\mapsto x^t$ on nonzero eigenvalues and $0$ on the kernel, i.e. negative powers are evaluated on the support and extended by zero (pp. 8, 14). `mlog2` is $\log_2$ on the support, $0$ on the kernel.
--   * $H(\rho)=-\mathrm{Tr}\,\rho\log_2\rho$; $H(A|B)=H(AB)-H(B)$; $h_2(t)=-t\log t-(1-t)\log(1-t)$ (p. 14); $D(\rho\|\sigma)=\mathrm{Tr}[\rho(\log\rho-\log\sigma)]$ (27); $I(A:B)=D(\rho_{AB}\|\rho_A\otimes\rho_B)$; partial traces $\mathrm{Tr}_A$, $\mathrm{Tr}_B$.
--   * The sandwiched Rényi divergence (26) $\tilde D_\alpha(\rho\|\sigma)=\frac1{\alpha-1}\log\mathrm{Tr}[(\sigma^{\frac{1-\alpha}{2\alpha}}\rho\sigma^{\frac{1-\alpha}{2\alpha}})^\alpha]$; the optimized conditional entropy (30) $\tilde H^\uparrow_\alpha(A|B)_\rho=-\inf_{\sigma_B}\tilde D_\alpha(\rho_{AB}\|I_A\otimes\sigma_B)$; the Rényi mutual information of a c-q state (11) $I_\alpha(X;B)_\omega=\inf_{\sigma_B}\tilde D_\alpha(\omega_{XB}\|\omega_X\otimes\sigma_B)$.
--   * The Schatten $\alpha$-norm of a positive operator $(\mathrm{Tr}X^\alpha)^{1/\alpha}$, the Frobenius norm $\|X\|_2$ and the operator norm $\|X\|_\infty$; probability vectors, c-q operators $\sum_xp_x|x\rangle\langle x|\otimes\rho^x$ and operators classical on $X$.
--
--   **Formalization Note** Logarithms are base two throughout (p. 8). $\tilde D_\alpha$ is real-valued and only ever evaluated against positive definite comparison operators; the infima in (30) and (11) range over positive definite density operators, which gives the paper's value (the divergence is $+\infty$ off support and $\sigma_\varepsilon=(1-\varepsilon)\sigma+\varepsilon I/d\ge(1-\varepsilon)\sigma$ shows the infimum over all states equals the one over faithful states). These infima are over nonempty sets bounded below ($\tilde D_\alpha(\rho_{AB}\|I_A\otimes\sigma)\ge-\log\dim A$, resp. $\ge0$), so the real `⨅` is the paper's infimum. $D(\rho\|\sigma)$ is real-valued and every use either assumes $\mathrm{supp}\,\rho\subseteq\mathrm{supp}\,\sigma$ or has it automatically. No published definition is reused: the platform's sandwiched-Rényi modules use natural logarithms and other support conventions.
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Sec. III A, Eqs. (26)-(30), p. 8; Eq. (11), p. 4; Sec. IV, p. 14

import Mathlib

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QCapStrongConverse

/-!
# States, matrix functions, entropies and divergences

Cheng–Tomamichel, *No information transmission through quantum channels above capacity*,
arXiv:2609.08998v1, Sec. III A, Eqs. (26)–(30), p. 8; Sec. IV, p. 14 (binary entropy).

Finite-dimensional systems are finite types; operators on a system `a` are `Matrix a a ℂ`; a
bipartite operator on `AB` is a `Matrix (a × b) (a × b) ℂ` (first factor first).

* Logarithms are base two throughout (p. 8).
* Matrix functions are taken by the continuous functional calculus of a Hermitian matrix.
  Powers are **generalized**: `gpow A t` applies `x ↦ x ^ t` to the nonzero eigenvalues and `0`
  to the zero eigenvalue, i.e. "negative powers are evaluated on the support and extended by zero"
  (pp. 8, 14). The logarithm `mlog2 A` applies `log₂` on the support and `0` on the kernel.
* `vnEntropy ρ = −Tr ρ log₂ ρ` (p. 8); `relEnt ρ σ = Tr[ρ(log₂ ρ − log₂ σ)]` (27), meaningful when
  `supp ρ ⊆ supp σ` — every use in this mission either assumes that support condition or has it
  automatically (mutual information, `I(A:B) = D(ρ_AB‖ρ_A ⊗ ρ_B)`).
* The sandwiched Rényi divergence (26) of order `α > 1` is used only against positive definite
  comparison operators, where it is finite; its optimized versions (30), (11) are infima over
  positive definite density operators `σ`, which have the same value as the paper's infima over all
  density operators (the divergence is `+∞` off support, and `σ_ε = (1−ε)σ + ε I/d ≥ (1−ε)σ`
  gives `D̃_α(ρ‖σ_ε) ≤ D̃_α(ρ‖σ) − log₂(1−ε)`).
-/

variable {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

/-- A density operator: positive semidefinite with unit trace. -/
def IsDensity (ρ : Matrix a a ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A strictly positive (faithful) density operator, the paper's `σ > 0`. -/
def IsPosDefDensity (ρ : Matrix a a ℂ) : Prop :=
  ρ.PosDef ∧ ρ.trace = 1

/-- The rank-one operator `|v⟩⟨v|`. -/
def ketbra (v : a → ℂ) : Matrix a a ℂ :=
  Matrix.vecMulVec v (star v)

/-- A unit vector. -/
def IsUnitVec (v : a → ℂ) : Prop :=
  star v ⬝ᵥ v = 1

/-- A pure state: `ρ = |v⟩⟨v|` for a unit vector `v`. -/
def IsPure (ρ : Matrix a a ℂ) : Prop :=
  ∃ v : a → ℂ, IsUnitVec v ∧ ρ = ketbra v

/-- The support of an operator, `supp A = range A` (as a subspace of `a → ℂ`). -/
def supp (A : Matrix a a ℂ) : Submodule ℂ (a → ℂ) :=
  LinearMap.range (Matrix.toLin' A)

/-- Generalized power `A ^ t` of a Hermitian matrix: `x ↦ x ^ t` on nonzero eigenvalues and
`0 ↦ 0`; for negative `t` this is the power on the support, extended by zero (pp. 8, 14). -/
def gpow (A : Matrix a a ℂ) (t : ℝ) : Matrix a a ℂ :=
  cfc (fun x : ℝ => if x = 0 then 0 else x ^ t) A

/-- Base-two matrix logarithm on the support, `0` on the kernel. -/
def mlog2 (A : Matrix a a ℂ) : Matrix a a ℂ :=
  cfc (fun x : ℝ => Real.logb 2 x) A

/-- Von Neumann entropy in bits, `H(ρ) = −Tr ρ log₂ ρ` (p. 8). -/
def vnEntropy (ρ : Matrix a a ℂ) : ℝ :=
  -(Matrix.trace (ρ * mlog2 ρ)).re

/-- Binary entropy in bits, `h₂(t) = −t log t − (1 − t) log(1 − t)` (p. 14); `h₂(0) = h₂(1) = 0`. -/
def binEntropy (t : ℝ) : ℝ :=
  -t * Real.logb 2 t - (1 - t) * Real.logb 2 (1 - t)

/-- Umegaki relative entropy in bits, `D(ρ‖σ) = Tr[ρ(log ρ − log σ)]` (27), logarithms on the
support. It is the paper's value whenever `supp ρ ⊆ supp σ`, the only case in which it is used. -/
def relEnt (ρ σ : Matrix a a ℂ) : ℝ :=
  (Matrix.trace (ρ * (mlog2 ρ - mlog2 σ))).re

/-- Partial trace over the first factor, `Tr_a : L(a ⊗ b) → L(b)`. -/
def ptraceLeft (ρ : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  fun j k => ∑ i, ρ (i, j) (i, k)

/-- Partial trace over the second factor, `Tr_b : L(a ⊗ b) → L(a)`. -/
def ptraceRight (ρ : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  fun i k => ∑ j, ρ (i, j) (k, j)

/-- Reassociate a tripartite operator `L(a ⊗ (b ⊗ c)) → L((a ⊗ b) ⊗ c)`. -/
def assoc3 (ρ : Matrix (a × (b × c)) (a × (b × c)) ℂ) : Matrix ((a × b) × c) ((a × b) × c) ℂ :=
  Matrix.reindex (Equiv.prodAssoc a b c).symm (Equiv.prodAssoc a b c).symm ρ

/-- Trace out the last factor of a tripartite operator, `Tr_c : L(a ⊗ (b ⊗ c)) → L(a ⊗ b)`. -/
def ptraceThird (ρ : Matrix (a × (b × c)) (a × (b × c)) ℂ) : Matrix (a × b) (a × b) ℂ :=
  ptraceRight (assoc3 ρ)

/-- Conditional entropy `H(A|B)_ρ = H(AB)_ρ − H(B)_ρ`. -/
def condEntropy (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  vnEntropy ρ - vnEntropy (ptraceLeft ρ)

/-- Mutual information `I(A:B)_ρ = D(ρ_AB ‖ ρ_A ⊗ ρ_B)` (p. 8). -/
def mutualInfo (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  relEnt ρ (ptraceRight ρ ⊗ₖ ptraceLeft ρ)

/-- The trace functional of the sandwiched Rényi divergence,
`Tr[(σ^{(1−α)/2α} ρ σ^{(1−α)/2α})^α]`. -/
def sandwichedTrace (α : ℝ) (ρ σ : Matrix a a ℂ) : ℝ :=
  (Matrix.trace (gpow (gpow σ ((1 - α) / (2 * α)) * ρ * gpow σ ((1 - α) / (2 * α))) α)).re

/-- Sandwiched Rényi divergence of order `α > 1` (26),
`D̃_α(ρ‖σ) = (α − 1)⁻¹ log₂ Tr[(σ^{(1−α)/2α} ρ σ^{(1−α)/2α})^α]`, used here only for positive
definite `σ` (where `supp ρ ⊆ supp σ` holds and the value is finite). -/
def sandwichedRenyi (α : ℝ) (ρ σ : Matrix a a ℂ) : ℝ :=
  (1 / (α - 1)) * Real.logb 2 (sandwichedTrace α ρ σ)

/-- Optimized sandwiched Rényi conditional entropy (30),
`H̃↑_α(A|B)_ρ = −inf_{σ_B} D̃_α(ρ_AB ‖ I_A ⊗ σ_B)`, the infimum over positive definite density
operators `σ_B` (same value as over all density operators). -/
def condRenyiUp (α : ℝ) (ρ : Matrix (a × b) (a × b) ℂ) : ℝ :=
  -⨅ σ : {σ : Matrix b b ℂ // IsPosDefDensity σ},
      sandwichedRenyi α ρ ((1 : Matrix a a ℂ) ⊗ₖ σ.1)

/-- Sandwiched Rényi mutual information of a c-q state (11),
`I_α(X;B)_ω = inf_{σ_B} D̃_α(ω_XB ‖ ω_X ⊗ σ_B)`, infimum over positive definite density operators. -/
def renyiMutualInfo (α : ℝ) (ω : Matrix (a × b) (a × b) ℂ) : ℝ :=
  ⨅ σ : {σ : Matrix b b ℂ // IsPosDefDensity σ},
      sandwichedRenyi α ω (ptraceRight ω ⊗ₖ σ.1)

/-- Schatten `α`-norm of a positive semidefinite operator, `‖X‖_α = (Tr X^α)^{1/α}`. -/
def schattenPSD (α : ℝ) (X : Matrix a a ℂ) : ℝ :=
  ((Matrix.trace (gpow X α)).re) ^ (1 / α)

/-- Schatten 2-norm (Frobenius norm) `‖X‖₂ = (Tr X†X)^{1/2}` of an arbitrary matrix. -/
def frobNorm (X : Matrix a b ℂ) : ℝ :=
  Real.sqrt (Matrix.trace (Xᴴ * X)).re

/-- Operator norm `‖X‖_∞` (largest singular value) of an arbitrary square matrix,
`‖X‖_∞ = sup_{‖v‖₂ = 1} ‖Xv‖₂`. -/
def opNorm (X : Matrix a a ℂ) : ℝ :=
  ⨆ v : {v : a → ℂ // IsUnitVec v}, Real.sqrt (star (X *ᵥ v.1) ⬝ᵥ (X *ᵥ v.1)).re

/-- A probability vector on a finite set. -/
def IsProbVec (p : a → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- The classical-quantum operator `Σ_x p_x |x⟩⟨x| ⊗ ρ^x` on `X ⊗ B` (classical label first). -/
def cqState (p : a → ℝ) (ρ : a → Matrix b b ℂ) : Matrix (a × b) (a × b) ℂ :=
  fun i j => if i.1 = j.1 then (p i.1 : ℂ) * ρ i.1 i.2 j.2 else 0

/-- An operator on `X ⊗ B` is classical on `X` (block diagonal in the label basis). -/
def IsClassicalOn (ρ : Matrix (a × b) (a × b) ℂ) : Prop :=
  ∀ i j : a × b, i.1 ≠ j.1 → ρ i j = 0

end QCapStrongConverse


