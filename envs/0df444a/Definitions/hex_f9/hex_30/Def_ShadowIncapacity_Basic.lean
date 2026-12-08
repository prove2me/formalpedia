-- Prove2me | Definitions.hex_f9.hex_30.Def_ShadowIncapacity_Basic
-- name    : ShadowIncapacity_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:01.905508+00:00
-- url     : https://prove2.me/theorems/f930f17d-e5de-5919-bbc7-239ff7a928eb
-- title:
--   Operators, linear maps on operators, channels, tensor products, Hilbert–Schmidt adjoints, partial transposes and Choi matrices
-- statement:
--   All Hilbert spaces are finite dimensional (Section S1). A system is a finite type $A$; $L(H_A)$ is the space of complex $A\times A$ matrices, with the standard basis as the fixed computational basis.
--   1. A map $\Phi:L(H_A)\to L(H_B)$ is a function on all operators. It is **complex-linear** if it is additive and commutes with complex scalars, and **adjoint preserving** if $\Phi(X^\dagger)=\Phi(X)^\dagger$.
--   2. A **state** is a positive semidefinite operator of trace one; a **faithful** state is positive definite. $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$ means $\operatorname{range}\rho\subseteq\operatorname{range}\sigma$.
--   3. For a reference $R$, $\Phi_R:=\mathrm{id}_R\otimes\Phi$ acts blockwise on $X=\sum_{r,r'}|r\rangle\langle r'|\otimes X_{rr'}$. $\Phi$ is **completely positive** if $\Phi_R$ is positive for every finite $R=\mathbb C^r$, **trace preserving** if $\operatorname{Tr}\Phi(X)=\operatorname{Tr}X$, and a **quantum channel** if it is complex-linear, CP and TP.
--   4. $M\otimes N$ and $N^{\otimes n}$ are defined on matrix units, $(M\otimes N)(E_{x_1x_1'}\otimes E_{x_2x_2'})=M(E_{x_1x_1'})\otimes N(E_{x_2x_2'})$, and extended linearly; $A^n=A_1\cdots A_n$ is indexed by $\mathrm{Fin}\,n\to A$.
--   5. The **Hilbert–Schmidt adjoint** $\Phi^\dagger$ is characterized by $\langle\Phi^\dagger(Z),X\rangle=\langle Z,\Phi(X)\rangle$ with $\langle X,Y\rangle=\operatorname{Tr}X^\dagger Y$: $\Phi^\dagger(Z)_{aa'}=\sum_{b,b'}\overline{\Phi(E_{aa'})_{bb'}}\,Z_{bb'}$.
--   6. $f(\rho)=U\operatorname{diag}(f(\lambda_i))U^\dagger$ for a Hermitian $\rho=U\operatorname{diag}(\lambda_i)U^\dagger$.
--   7. Partial transposes $X^{T_A}$, $X^{T_B}$ on the first and second factors. The Choi matrix is $C_\Phi=\sum_{a,a'}|a\rangle\langle a'|\otimes\Phi(|a\rangle\langle a'|)$. A **PPT channel** is a channel with $C_\Phi^{T_B}\succeq0$ (Section 1).
--   8. $\Phi_A=|\Phi\rangle\langle\Phi|$ with $|\Phi\rangle=d^{-1/2}\sum_i|ii\rangle$, and the swap $F=\sum_{i,j}|i\rangle\langle j|\otimes|j\rangle\langle i|$ (Eq. (S89)).
--   9. A positive operator on $H_A\otimes H_B$ is **separable** if it is a finite sum $\sum_i\alpha_i\otimes\beta_i$ with $\alpha_i,\beta_i\succeq0$.
--
--   **Formalization Note** Maps are plain functions (as in the published `QAlgorithms.Superop`), with linearity a separate predicate, so non-linear maps are excluded exactly where the paper speaks of linear maps or channels. A finite reference $R$ is `Fin r` for some $r$; every finite-dimensional Hilbert space is isomorphic to one of these. $\Phi_R$ puts the reference first. On linear maps the matrix-unit formulas for $M\otimes N$, $N^{\otimes n}$ and $\Phi^\dagger$ are the usual tensor product and adjoint. $f(\rho)$ is $0$ on a non-Hermitian $\rho$; it is applied only to states.
-- source:
--   arXiv:2607.24693v3, Section S1, pp. S1–S2 (PDF 10–11); Section 1, p. 1; Eqs. (S89)–(S90), p. S17 (PDF 26)

import Mathlib
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_65.hex_a3.Def_BenyOreshkov_AQEC_stinespringMap

/-!
# Operators, linear maps on operators, channels, tensor products and Choi matrices

Zhu and Wang, *Quantum incapacity from observable shadows*, arXiv:2607.24693v3, Section S1
(p. S1–S2, PDF 10–11), Section 1 (p. 1) and Eqs. (S89)–(S91) (p. S17, PDF 26).

Standing conventions of Section S1: all Hilbert spaces are finite dimensional; a system is a finite
type `A` and `L(H_A)` is `Matrix A A ℂ` (its fixed computational basis is the standard basis of `A`);
a linear map `Φ : L(H_A) → L(H_B)` is a function `Op A → Op B` (linearity is a separate predicate,
as in the published `QAlgorithms.Superop`). A reference system `R` is `Fin r` for some `r : ℕ`
(every finite-dimensional Hilbert space is isomorphic to one of these), placed first:
`Φ_R := id_R ⊗ Φ` acts on `Op (R × A)`. Quantum channels are completely positive and trace
preserving. The Hilbert–Schmidt inner product is `⟨X, Y⟩ = Tr X† Y`.
-/

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators

noncomputable section

/-- Operators `L(H_A)` on the system with finite basis `A`. -/
abbrev Op (A : Type) : Type := Matrix A A ℂ

/-- A map `L(H_A) → L(H_B)` (a function on all operators; linearity is `IsCLinear`). -/
abbrev SOp (A B : Type) : Type := Op A → Op B

variable {A B C D R : Type}

/-- `Φ` is complex-linear on all of `L(H_A)`. -/
def IsCLinear (Φ : SOp A B) : Prop :=
  (∀ X Y : Op A, Φ (X + Y) = Φ X + Φ Y) ∧ ∀ (c : ℂ) (X : Op A), Φ (c • X) = c • Φ X

/-- `Φ` is adjoint preserving: `Φ(X†) = Φ(X)†` for every operator `X`. -/
def IsAdjPres (Φ : SOp A B) : Prop :=
  ∀ X : Op A, Φ Xᴴ = (Φ X)ᴴ

/-- A density operator (state): positive semidefinite with unit trace. -/
def IsDensity [Fintype A] (ρ : Op A) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A faithful state: positive definite (`ρ ≻ 0`) with unit trace. -/
def IsFaithfulState [Fintype A] (ρ : Op A) : Prop :=
  ρ.PosDef ∧ ρ.trace = 1

/-- `supp ρ ⊆ supp σ`, i.e. the range of `ρ` is contained in the range of `σ` (for positive
semidefinite operators the support is the range). -/
def SuppLE [Fintype A] (ρ σ : Op A) : Prop :=
  LinearMap.range ρ.mulVecLin ≤ LinearMap.range σ.mulVecLin

/-- The reference amplification `Φ_R = id_R ⊗ Φ : L(H_R ⊗ H_A) → L(H_R ⊗ H_B)`, acting on each
block `X_{r r'} ∈ L(H_A)` of `X = Σ |r⟩⟨r'| ⊗ X_{r r'}`. The reference is the first factor. -/
def ampR (Φ : SOp A B) : SOp (R × A) (R × B) :=
  fun X => Matrix.of fun x y => Φ (Matrix.of fun a a' => X (x.1, a) (y.1, a')) x.2 y.2

/-- Complete positivity: `id_R ⊗ Φ` maps positive semidefinite operators to positive semidefinite
operators for every finite reference `R = Fin r`. The output index type `B` is arbitrary, so this
also covers maps into superoperator spaces (`L(K_B)` as matrices indexed by `B × B`). -/
def IsCP [Fintype A] [Fintype B] (Φ : SOp A B) : Prop :=
  ∀ (r : ℕ) (X : Op (Fin r × A)), X.PosSemidef → (ampR (R := Fin r) Φ X).PosSemidef

/-- Trace preservation on every operator. -/
def IsTP [Fintype A] [Fintype B] (Φ : SOp A B) : Prop :=
  ∀ X : Op A, (Φ X).trace = X.trace

/-- A quantum channel: complex-linear, completely positive and trace preserving (Section S1). -/
def IsChannel [Fintype A] [Fintype B] (Φ : SOp A B) : Prop :=
  IsCLinear Φ ∧ IsCP Φ ∧ IsTP Φ

/-- The tensor product `M ⊗ N : L(H_{A₁} ⊗ H_{A₂}) → L(H_{B₁} ⊗ H_{B₂})` of two maps, defined on
matrix units by `(M ⊗ N)(E_{x₁x₁'} ⊗ E_{x₂x₂'}) = M(E_{x₁x₁'}) ⊗ N(E_{x₂x₂'})` and extended
linearly. -/
def tensorMap [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (M : SOp A C) (N : SOp B D) : SOp (A × B) (C × D) :=
  fun X => Matrix.of fun y y' =>
    ∑ x : A × B, ∑ x' : A × B,
      X x x' * (M (Matrix.single x.1 x'.1 1) y.1 y'.1 * N (Matrix.single x.2 x'.2 1) y.2 y'.2)

/-- The tensor power `N^{⊗n} : L(H_A^{⊗n}) → L(H_B^{⊗n})`; the `n` copies of `A` are indexed by
`Fin n → A` (`A^n = A₁ ⋯ A_n`). Defined on matrix units by
`N^{⊗n}(⊗_i E_{x_i x_i'}) = ⊗_i N(E_{x_i x_i'})` and extended linearly. -/
def tensorPow [Fintype A] [DecidableEq A] (N : SOp A B) (n : ℕ) : SOp (Fin n → A) (Fin n → B) :=
  fun X => Matrix.of fun y y' =>
    ∑ x : Fin n → A, ∑ x' : Fin n → A,
      X x x' * ∏ i : Fin n, N (Matrix.single (x i) (x' i) 1) (y i) (y' i)

/-- The Hilbert–Schmidt adjoint `Φ† : L(H_B) → L(H_A)` of a linear map `Φ : L(H_A) → L(H_B)`,
characterized by `⟨Φ†(Z), X⟩ = ⟨Z, Φ(X)⟩` with `⟨X, Y⟩ = Tr X†Y`:
`Φ†(Z)_{a a'} = ⟨E_{a a'}, Φ†(Z)⟩ = ⟨Φ(E_{a a'}), Z⟩ = Σ_{b b'} conj(Φ(E_{a a'})_{b b'}) Z_{b b'}`. -/
def hsAdj [DecidableEq A] [Fintype B] (Φ : SOp A B) : SOp B A :=
  fun Z => Matrix.of fun a a' => ∑ b, ∑ b', star (Φ (Matrix.single a a' 1) b b') * Z b b'

/-- Functional calculus `f(ρ) = U diag(f(λ_i)) U†` of a Hermitian operator with spectral
decomposition `ρ = U diag(λ_i) U†` (`0` on a non-Hermitian operator, never used). -/
def hermFun [Fintype A] [DecidableEq A] (f : ℝ → ℝ) (ρ : Op A) : Op A :=
  if h : ρ.IsHermitian then
    (h.eigenvectorUnitary : Op A) * Matrix.diagonal (fun i => ((f (h.eigenvalues i) : ℝ) : ℂ)) *
      star (h.eigenvectorUnitary : Op A)
  else 0

/-- Partial transpose on the first factor: `(X^{T_A})_{(i,j),(k,l)} = X_{(k,j),(i,l)}`. -/
def ptA (X : Op (A × B)) : Op (A × B) :=
  Matrix.of fun x y => X (y.1, x.2) (x.1, y.2)

/-- Partial transpose on the second factor: `(X^{T_B})_{(i,j),(k,l)} = X_{(i,l),(k,j)}`. -/
def ptB (X : Op (A × B)) : Op (A × B) :=
  Matrix.of fun x y => X (x.1, y.2) (y.1, x.2)

/-- The unnormalized Choi matrix `C_Φ = Σ_{a,a'} |a⟩⟨a'| ⊗ Φ(|a⟩⟨a'|)` (input first). -/
def choiMatrix [DecidableEq A] (Φ : SOp A B) : Op (A × B) :=
  Matrix.of fun x y => Φ (Matrix.single x.1 y.1 1) x.2 y.2

/-- A PPT channel (Section 1, p. 1): a channel whose Choi operator has positive partial transpose
(partial transpose on the output factor). -/
def IsPPTChannel [Fintype A] [DecidableEq A] [Fintype B] (Φ : SOp A B) : Prop :=
  IsChannel Φ ∧ (ptB (choiMatrix Φ)).PosSemidef

/-- The normalized maximally entangled projector `Φ_A = |Φ⟩⟨Φ|`, `|Φ⟩ = d^{-1/2} Σ_i |i⟩|i⟩`
(Eq. (S89)), on `H_A ⊗ H_A`. -/
def maxEnt (A : Type) [Fintype A] [DecidableEq A] : Op (A × A) :=
  Matrix.of fun x y => if x.1 = x.2 ∧ y.1 = y.2 then ((Fintype.card A : ℂ))⁻¹ else 0

/-- The swap `F = Σ_{i,j} |i⟩⟨j| ⊗ |j⟩⟨i|` on `H_A ⊗ H_A`. -/
def swapOp (A : Type) [DecidableEq A] : Op (A × A) :=
  Matrix.of fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

/-- Separability of a (not necessarily normalized) positive operator on `H_A ⊗ H_B`: a finite
sum of products of positive semidefinite operators. -/
def IsSeparable [Fintype A] [Fintype B] (ρ : Op (A × B)) : Prop :=
  ∃ (k : ℕ) (α : Fin k → Op A) (β : Fin k → Op B),
    (∀ i, (α i).PosSemidef ∧ (β i).PosSemidef) ∧ ρ = ∑ i, α i ⊗ₖ β i

/-- The rank-one operator `|v⟩⟨v|`. -/
def ketbra (v : A → ℂ) : Op A :=
  Matrix.of fun x y => v x * star (v y)

end

end ShadowIncapacity


