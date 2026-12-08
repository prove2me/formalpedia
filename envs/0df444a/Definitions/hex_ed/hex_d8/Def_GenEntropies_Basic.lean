-- Prove2me | Definitions.hex_ed.hex_d8.Def_GenEntropies_Basic
-- name    : GenEntropies_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:47.161325+00:00
-- url     : https://prove2.me/theorems/edd830ec-468e-5c10-8a25-880c12dcddf5
-- title:
--   States, tests, functional calculus, trace norm, partial traces, tensor powers, CQ states, maps, group twirl, generalized trace distance, generalized fidelity and purified distance
-- statement:
--   Finite-dimensional Hilbert spaces are $\mathbb C^d$ for a finite index set $d$; operators are complex $d\times d$ matrices, $\mathcal H_A\otimes\mathcal H_B$ has index set $a\times b$, and $X\otimes Y$ is the Kronecker product. $A\le B$ means $B-A\succeq0$.
--
--   - $\mathcal S(\mathcal H)=\{\rho\succeq0:\operatorname{Tr}\rho=1\}$ (states), $\mathcal S_\le(\mathcal H)=\{\rho\succeq0: 0<\operatorname{Tr}\rho\le1\}$ (subnormalized states); a test is $0\le Q\le 1$.
--   - For Hermitian $A=\sum_i\lambda_i|e_i\rangle\langle e_i|$ and $f:\mathbb R\to\mathbb R$, $f(A)=\sum_i f(\lambda_i)|e_i\rangle\langle e_i|$: the square root $\sqrt A$, the generalized inverse square root $A^{-1/2}$ ($\lambda\mapsto\lambda^{-1/2}$ for $\lambda>0$, $0$ on the kernel), the positive part $(A)_+$ and the base-2 logarithm ($\log 0:=0$ on the kernel).
--   - $\|X\|_1=\operatorname{Tr}\sqrt{X^\dagger X}$; $\lambda_{\max}(A)$ the largest eigenvalue; $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ means $\ker\sigma\subseteq\ker\rho$.
--   - Partial traces $\operatorname{Tr}_A$, $\operatorname{Tr}_B$ on $\mathcal H_A\otimes\mathcal H_B$; the tensor power $X^{\otimes n}$ on $\mathcal H^{\otimes n}$ (index set $d^n$) and $\rho_{AB}^{\otimes n}$ regrouped on $\mathcal H_A^{\otimes n}\otimes\mathcal H_B^{\otimes n}$.
--   - The classical-quantum state $\rho_{XB}=\sum_x p(x)|x\rangle\langle x|\otimes\rho_B^x$ for a probability distribution $p$ on a finite set $X$.
--   - For linear maps $\mathcal E:L(\mathcal H)\to L(\mathcal H')$: trace non-increasing ($\operatorname{Tr}\mathcal E(X)\le\operatorname{Tr}X$ for $X\succeq0$), sub-unital ($\mathcal E(1)\le1$), TP-CPM (completely positive and trace preserving).
--   - The group twirl $\mathcal E_G(X)=\frac1{|G|}\sum_{g\in G}U_gXU_g^\dagger$ for a unitary representation $U$ of a finite group $G$, and $|\psi\rangle\langle\psi|$ for a vector $\psi$.
--   - For positive semidefinite $\rho,\sigma$ of trace at most one: the generalized trace distance $D(\rho,\sigma)=\frac12\|\rho-\sigma\|_1+\frac12|\operatorname{Tr}\rho-\operatorname{Tr}\sigma|$, the generalized fidelity $F(\rho,\sigma)=\|\sqrt\rho\sqrt\sigma\|_1+\sqrt{(1-\operatorname{Tr}\rho)(1-\operatorname{Tr}\sigma)}$ and the purified distance $P(\rho,\sigma)=\sqrt{1-F(\rho,\sigma)^2}$.
--
--   **Formalization Note** Linear maps, complete positivity, trace preservation and the tensor product of maps are the published `MatrixMap`, `IsCompletelyPositive`, `IsTracePreserving` and `⊗ₖₘ`. Functional calculus is Mathlib's spectral `Matrix.IsHermitian.cfc` (value $0$ on non-Hermitian input, never used). Traces of Hermitian products are taken as real parts.
-- source:
--   Dupuis, Krämer, Faist, Renes, Renner, Generalized Entropies, arXiv:1211.3141v2, Section 2.1, pp. 4-5; Section 5, p. 13

import Mathlib
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled

set_option autoImplicit false

open Matrix ComplexOrder Kronecker MatrixMap

/-!
Operators, states, maps and distances (Dupuis, Krämer, Faist, Renes, Renner, *Generalized
Entropies*, arXiv:1211.3141v2, Section 2.1, pp. 4-5; Section 5, p. 13).

A finite-dimensional Hilbert space is `ℂ^d` for a finite index type `d`; operators are complex
matrices `Matrix d d ℂ`. A bipartite space `H_A ⊗ H_B` is the index type `a × b`, and `X ⊗ Y` is
the Kronecker product `X ⊗ₖ Y`. Operator inequalities `A ≤ B` are written `(B - A).PosSemidef`
(the Loewner order); a scalar compared with an operator is that multiple of the identity.
Linear maps `L(H) → L(H')` are the published `MatrixMap` with the published predicates
`MatrixMap.IsCompletelyPositive` and `MatrixMap.IsTracePreserving`; `⊗ₖₘ` is the tensor product
of maps. All logarithms are base 2.
-/

namespace GenEntropies

noncomputable section

/-- A quantum state (density operator), `ρ ∈ S(H)`: positive semidefinite with `Tr ρ = 1`. -/
def IsState {d : Type*} [Fintype d] (ρ : Matrix d d ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A subnormalized state, `ρ ∈ S≤(H)`: positive semidefinite with `0 < Tr ρ ≤ 1`. -/
def IsSubState {d : Type*} [Fintype d] (ρ : Matrix d d ℂ) : Prop :=
  ρ.PosSemidef ∧ 0 < ρ.trace.re ∧ ρ.trace.re ≤ 1

/-- A test (two-outcome POVM element) `0 ≤ Q ≤ 1`. -/
def IsTest {d : Type*} [Fintype d] [DecidableEq d] (Q : Matrix d d ℂ) : Prop :=
  Q.PosSemidef ∧ (1 - Q).PosSemidef

/-- Functional calculus of a Hermitian operator: `f(A) = U diag(f(λ_i)) U†` for the spectral
decomposition of `A` (Mathlib's `Matrix.IsHermitian.cfc`). Only applied to Hermitian `A`; the value
`0` on non-Hermitian inputs is never used. -/
def hfun {d : Type*} [Fintype d] [DecidableEq d] (f : ℝ → ℝ) (A : Matrix d d ℂ) :
    Matrix d d ℂ :=
  if h : A.IsHermitian then h.cfc f else 0

/-- The positive semidefinite square root `√A` of a positive semidefinite operator. -/
def msqrt {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) : Matrix d d ℂ :=
  hfun Real.sqrt A

/-- The generalized (pseudo-)inverse square root `A^{-1/2}`, taken on the support of `A`:
eigenvalues `λ > 0` become `λ^{-1/2}`, and the kernel of `A` is mapped to `0`. -/
def pinvSqrt {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) : Matrix d d ℂ :=
  hfun (fun x => if 0 < x then (Real.sqrt x)⁻¹ else 0) A

/-- The positive part `(A)_+` of a Hermitian operator (eigenvalues `λ ↦ max λ 0`). -/
def posPart {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) : Matrix d d ℂ :=
  hfun (fun x => max x 0) A

/-- The base-2 matrix logarithm `log A` of a positive semidefinite operator, with the convention
`log 0 = 0` on the kernel (only used where the kernel does not contribute). -/
def mlog2 {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) : Matrix d d ℂ :=
  hfun (Real.logb 2) A

/-- The trace norm `‖X‖₁ = Tr √(X† X)` (the sum of the singular values of `X`). -/
def traceNorm {d : Type*} [Fintype d] [DecidableEq d] (X : Matrix d d ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self X).eigenvalues i)

/-- The largest eigenvalue `λ_max(A) = ‖A‖_∞` of a positive semidefinite operator. -/
def lambdaMax {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) : ℝ :=
  if h : A.IsHermitian then ⨆ i, h.eigenvalues i else 0

/-- Support inclusion `supp ρ ⊆ supp σ`, i.e. `ker σ ⊆ ker ρ`. -/
def SuppLE {d : Type*} [Fintype d] (ρ σ : Matrix d d ℂ) : Prop :=
  ∀ v : d → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0

/-- The partial trace over the first factor, `X_B = Tr_A X_{AB}`. -/
def ptraceA {a b : Type*} [Fintype a] (X : Matrix (a × b) (a × b) ℂ) : Matrix b b ℂ :=
  fun j j' => ∑ i, X (i, j) (i, j')

/-- The partial trace over the second factor, `X_A = Tr_B X_{AB}`. -/
def ptraceB {a b : Type*} [Fintype b] (X : Matrix (a × b) (a × b) ℂ) : Matrix a a ℂ :=
  fun i i' => ∑ j, X (i, j) (i', j)

/-- The `n`-fold tensor power `X^{⊗n}` on `H^{⊗n}` (index type `Fin n → d`). -/
def tensorPowOp {d : Type*} (X : Matrix d d ℂ) (n : ℕ) :
    Matrix (Fin n → d) (Fin n → d) ℂ :=
  fun x y => ∏ i, X (x i) (y i)

/-- The tensor power `ρ_{AB}^{⊗n}` regrouped as an operator on `A^n ⊗ B^n`
(`(H_A ⊗ H_B)^{⊗n} ≅ H_A^{⊗n} ⊗ H_B^{⊗n}`; index type `(Fin n → a) × (Fin n → b)`). -/
def tensorPowAB {a b : Type*} (ρ : Matrix (a × b) (a × b) ℂ) (n : ℕ) :
    Matrix ((Fin n → a) × (Fin n → b)) ((Fin n → a) × (Fin n → b)) ℂ :=
  fun x y => ∏ i, ρ (x.1 i, x.2 i) (y.1 i, y.2 i)

/-- The classical-quantum state `ρ_{XB} = Σ_x p(x) |x⟩⟨x| ⊗ ρ^x_B` (p. 5). -/
def cqState {X b : Type*} [Fintype X] [DecidableEq X] (p : X → ℝ) (ρx : X → Matrix b b ℂ) :
    Matrix (X × b) (X × b) ℂ :=
  ∑ x, ((p x : ℂ) • (Matrix.single x x (1 : ℂ) ⊗ₖ ρx x))

/-- A probability distribution on a finite set. -/
def IsProbDist {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- A trace-non-increasing map: `Tr E(X) ≤ Tr X` for every `X ≥ 0`. -/
def IsTraceNonIncreasing {d d' : Type*} [Fintype d] [Fintype d'] (E : MatrixMap d d' ℂ) :
    Prop :=
  ∀ X : Matrix d d ℂ, X.PosSemidef → (E X).trace.re ≤ X.trace.re

/-- A sub-unital map: `E(1) ≤ 1`. -/
def IsSubUnital {d d' : Type*} [Fintype d] [DecidableEq d] [Fintype d'] [DecidableEq d']
    (E : MatrixMap d d' ℂ) : Prop :=
  (1 - E 1).PosSemidef

/-- A trace-preserving completely positive map (TP-CPM). -/
def IsTPCPM {d d' : Type*} [Fintype d] [DecidableEq d] [Fintype d'] (E : MatrixMap d d' ℂ) :
    Prop :=
  E.IsCompletelyPositive ∧ E.IsTracePreserving

/-- The group twirl `E_G(X) = (1/|G|) Σ_{g ∈ G} U_g X U_g†` of a unitary representation
`U : G → U(H)` of a finite group (Section 5, p. 13). -/
def twirl {G d : Type*} [Group G] [Fintype G] [Fintype d] [DecidableEq d]
    (U : G →* Matrix.unitaryGroup d ℂ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g, ((U g : Matrix d d ℂ) * X * star (U g : Matrix d d ℂ))

/-- The rank-one operator `|ψ⟩⟨ψ|`. -/
def proj {d : Type*} (ψ : d → ℂ) : Matrix d d ℂ :=
  Matrix.vecMulVec ψ (star ψ)

/-- The generalized trace distance `D(ρ,σ) = ½‖ρ − σ‖₁ + ½|Tr ρ − Tr σ|` (p. 5). -/
def genTraceDist {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) : ℝ :=
  traceNorm (ρ - σ) / 2 + |ρ.trace.re - σ.trace.re| / 2

/-- The generalized fidelity `F(ρ,σ) = ‖√ρ √σ‖₁ + √((1 − Tr ρ)(1 − Tr σ))` of positive
semidefinite operators of trace at most one (p. 5). -/
def genFidelity {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) : ℝ :=
  traceNorm (msqrt ρ * msqrt σ) + Real.sqrt ((1 - ρ.trace.re) * (1 - σ.trace.re))

/-- The purified distance `P(ρ,σ) = √(1 − F(ρ,σ)²)` (p. 5). -/
def purifiedDist {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ) : ℝ :=
  Real.sqrt (1 - genFidelity ρ σ ^ 2)

end

end GenEntropies


