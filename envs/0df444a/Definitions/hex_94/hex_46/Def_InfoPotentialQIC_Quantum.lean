-- Prove2me | Definitions.hex_94.hex_46.Def_InfoPotentialQIC_Quantum
-- name    : InfoPotentialQIC_Quantum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:04.665332+00:00
-- url     : https://prove2.me/theorems/94469357-eb8b-5307-832e-1887a049baf4
-- title:
--   Density operators, partial traces, von Neumann entropy, (conditional) mutual information and relative entropy in bits, trace norm, root fidelity
-- statement:
--   Registers are finite sets $\iota$ and operators are complex $\iota\times\iota$ matrices; a composite register $A\otimes B$ is indexed by $A\times B$ and $M\otimes N$ is the Kronecker product. A **density operator** is a positive semidefinite matrix of trace one; $\alpha$ is a **positive definite density operator** if moreover $\alpha\succ0$. $A\preceq B$ means $B-A\succeq0$; $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ means the range of $\rho$ lies in the range of $\sigma$, and $P_\sigma$ is the spectral projection of $\sigma$ onto its nonzero eigenvalues. An isometry is $U$ with $U^\dagger U=I$.
--
--   For a vector $\psi$, $\langle\psi|\varphi\rangle=\sum_i\overline{\psi_i}\varphi_i$, $\|\psi\|_2$ is the Euclidean norm, $|\psi\rangle\langle\psi|$ the rank-one operator, and for $\psi$ on $I\otimes J$ the reduced operator $\operatorname{Tr}_J|\psi\rangle\langle\psi|$. Partial traces $\operatorname{Tr}_A$, $\operatorname{Tr}_B$ on $A\otimes B$, and on $T\otimes K\otimes C$ the partial trace $\operatorname{Tr}_C$.
--
--   **Definition 2.1.** $S(\rho)=-\operatorname{Tr}\rho\log_2\rho$ (with $0\log0=0$), $I(A:B)_\rho=S(A)+S(B)-S(AB)$ and
--   $$I(T:C\mid K)_\rho=S(TK)+S(KC)-S(K)-S(TKC).$$
--   The quantum relative entropy is $D(\rho\|\sigma)=\operatorname{Tr}\rho(\log_2\rho-\log_2\sigma)$ when $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, and $+\infty$ otherwise (valued in the extended reals). The classical–quantum state of an ensemble is $\sum_xp(x)|x\rangle\langle x|\otimes\omega_x$.
--
--   **Definition 2.4.** $\|M\|_1=\operatorname{Tr}\sqrt{M^\dagger M}$ and the root fidelity $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1$.
--
--   **Formalization Note** Matrix functions ($\log_2$, $\sqrt{\cdot}$, the support projection) use the continuous functional calculus of Hermitian matrices; entropies are applied only to Hermitian (density) operators. Logarithms are base 2 (the paper writes "log"; Lemma 6.1 requires bits).
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Definition 2.1, p. 6; Definition 2.4, p. 7

import Mathlib

/-!
# Finite-dimensional quantum information: states, partial traces, entropies (bits), trace norm,
root fidelity, supports

Yao and Zhou, *Information Potential: A Variational Approach to Quantum Information Complexity*,
arXiv:2609.39328v2, Section 2.1, Definition 2.1 (p. 6) and Definition 2.4 (p. 7).

Registers are finite types; operators are complex matrices indexed by them; a register `A ⊗ B` is
the product index type `A × B` and `M ⊗ N` is the Kronecker product `M ⊗ₖ N`. The logarithm in
the entropies is `log₂` (bits).
-/

open Matrix ComplexConjugate
open scoped ComplexOrder

noncomputable section

namespace InfoPotentialQIC

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A density operator: positive semidefinite with unit trace. -/
def IsDensity (ρ : Matrix ι ι ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- A positive definite density operator (the reference state `α_T` of Definition 3.1). -/
def IsPosDefDensity (ρ : Matrix ι ι ℂ) : Prop := ρ.PosDef ∧ ρ.trace = 1

/-- Loewner order `A ⪯ B`, i.e. `B − A` is positive semidefinite. -/
def LoewnerLE (A B : Matrix ι ι ℂ) : Prop := (B - A).PosSemidef

/-- `supp ρ ⊆ supp σ`: the range of `ρ` is contained in the range of `σ`. -/
def SuppLE (ρ σ : Matrix ι ι ℂ) : Prop :=
  LinearMap.range (Matrix.toLin' ρ) ≤ LinearMap.range (Matrix.toLin' σ)

/-- The orthogonal projection onto `supp σ` (for Hermitian `σ`): the spectral projection of `σ`
onto its nonzero eigenvalues. -/
def suppProj (σ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if x = 0 then (0 : ℝ) else 1) σ

/-- An isometry `U : ℂ^ι → ℂ^κ`, i.e. `U† U = I`. -/
def IsIsometry {κ : Type} [Fintype κ] (U : Matrix κ ι ℂ) : Prop := Uᴴ * U = 1

/-- A unitary on `ℂ^ι`. -/
def IsUnitaryMat (U : Matrix ι ι ℂ) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-! ### Vectors -/

/-- The Hermitian inner product `⟨ψ|φ⟩ = Σ_i conj(ψ_i) φ_i` (antilinear in the first slot). -/
def braket (ψ φ : ι → ℂ) : ℂ := ∑ i, conj (ψ i) * φ i

/-- The Euclidean norm `‖ψ‖₂`. -/
def vnorm (ψ : ι → ℂ) : ℝ := Real.sqrt (∑ i, ‖ψ i‖ ^ 2)

/-- A unit vector. -/
def IsUnitVec (ψ : ι → ℂ) : Prop := ∑ i, ‖ψ i‖ ^ 2 = 1

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def pureDM (ψ : ι → ℂ) : Matrix ι ι ℂ := fun i j => ψ i * conj (ψ j)

/-- Reduced density operator of a vector on `I ⊗ J` on the first factor:
`Tr_J |ψ⟩⟨ψ|`, entry `(i, i') ↦ Σ_j ψ(i,j) conj ψ(i',j)`. -/
def reduce {I J : Type} [Fintype J] (ψ : I × J → ℂ) : Matrix I I ℂ :=
  fun i i' => ∑ j, ψ (i, j) * conj (ψ (i', j))

/-! ### Partial traces -/

/-- Partial trace over the left factor: `Tr_A ρ_{AB} = ρ_B`. -/
def ptraceL {A B : Type} [Fintype A] (ρ : Matrix (A × B) (A × B) ℂ) : Matrix B B ℂ :=
  fun b b' => ∑ a, ρ (a, b) (a, b')

/-- Partial trace over the right factor: `Tr_B ρ_{AB} = ρ_A`. -/
def ptraceR {A B : Type} [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) : Matrix A A ℂ :=
  fun a a' => ∑ b, ρ (a, b) (a', b)

/-- On a tripartite register `T ⊗ (K ⊗ C)`, the partial trace over `C`: `ρ_{TKC} ↦ ρ_{TK}`. -/
def traceC {T K C : Type} [Fintype C] (ρ : Matrix (T × (K × C)) (T × (K × C)) ℂ) :
    Matrix (T × K) (T × K) ℂ :=
  fun tk tk' => ∑ c, ρ (tk.1, (tk.2, c)) (tk'.1, (tk'.2, c))

/-! ### Entropies (Definition 2.1), in bits -/

/-- Von Neumann entropy `S(ρ) = −Tr ρ log₂ ρ` (with `0 log 0 = 0`), computed by the continuous
functional calculus of the Hermitian matrix `ρ`. -/
def vnEntropy (ρ : Matrix ι ι ℂ) : ℝ :=
  (Matrix.trace (cfc (fun x : ℝ => -(x * Real.logb 2 x)) ρ)).re

/-- Mutual information `I(A : B)_ρ = S(A) + S(B) − S(AB)` of `ρ` on `A ⊗ B` (bits). -/
def mutualInfo {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  vnEntropy (ptraceR ρ) + vnEntropy (ptraceL ρ) - vnEntropy ρ

/-- Conditional mutual information `I(T : C | K)_ρ = S(TK) + S(KC) − S(K) − S(TKC)` of `ρ` on
`T ⊗ (K ⊗ C)` (bits). -/
def condMutualInfo {T K C : Type} [Fintype T] [DecidableEq T] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C] (ρ : Matrix (T × (K × C)) (T × (K × C)) ℂ) : ℝ :=
  vnEntropy (traceC ρ) + vnEntropy (ptraceL ρ) - vnEntropy (ptraceR (ptraceL ρ)) - vnEntropy ρ

/-- Quantum relative entropy (Definition 2.1), in bits:
`D(ρ‖σ) = Tr ρ(log₂ ρ − log₂ σ)` when `supp ρ ⊆ supp σ`, and `+∞` otherwise (logarithms by the
functional calculus, `log₂ 0 := 0`, so only the supports enter). -/
def relEntropy (ρ σ : Matrix ι ι ℂ) : EReal :=
  open Classical in
  if SuppLE ρ σ then
    (((Matrix.trace (ρ * (cfc (Real.logb 2) ρ - cfc (Real.logb 2) σ))).re : ℝ) : EReal)
  else ⊤

/-- The classical–quantum state `Σ_x p(x) |x⟩⟨x| ⊗ ω_x` on `X ⊗ B`. -/
def cqState {X B : Type} [DecidableEq X] (p : X → ℝ) (ω : X → Matrix B B ℂ) :
    Matrix (X × B) (X × B) ℂ :=
  fun xb xb' => if xb.1 = xb'.1 then (p xb.1 : ℂ) * ω xb.1 xb.2 xb'.2 else 0

/-! ### Trace norm and root fidelity (Definition 2.4) -/

/-- Trace norm `‖M‖₁ = Tr √(M† M)`. -/
def traceNorm (M : Matrix ι ι ℂ) : ℝ := (Matrix.trace (cfc Real.sqrt (Mᴴ * M))).re

/-- Root fidelity `F(ρ, σ) = ‖√ρ √σ‖₁`. -/
def rootFidelity (ρ σ : Matrix ι ι ℂ) : ℝ := traceNorm (cfc Real.sqrt ρ * cfc Real.sqrt σ)

end InfoPotentialQIC


