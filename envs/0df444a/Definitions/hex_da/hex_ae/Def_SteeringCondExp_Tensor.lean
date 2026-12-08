-- Prove2me | Definitions.hex_da.hex_ae.Def_SteeringCondExp_Tensor
-- name    : SteeringCondExp_Tensor
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:32:32.689501+00:00
-- url     : https://prove2.me/theorems/daae254a-d77e-5a7d-afcc-c7b8f7f79ff8
-- title:
--   Hilbert tensor products, $M\bar\otimes B(K)$, compressions and finite Jones–Kosaki–Longo index
-- statement:
--   1. A **Hilbert tensor product** $L=H_0\otimes H_1$ is given by a bounded bilinear $\tau(a,b)=a\otimes b$ with $\langle a\otimes b,c\otimes d\rangle=\langle a,c\rangle\langle b,d\rangle$ and dense span of the elementary tensors (this determines $L$ up to a unique unitary). $T=x\otimes y$ means $T(a\otimes b)=xa\otimes yb$.
--   2. $S\otimes1=\{x\otimes1:x\in S\}$ and the von Neumann tensor product $M\bar\otimes B(H_1)=(M'\otimes 1)'$.
--   3. For a closed subspace $K=pH$: the compression of $X\in B(H)$ to an operator on $K$, and the lift of an operator $Y$ on $K$ to $pYp$ on $H$.
--   4. **Complete positivity** on $S$ of a map $\Phi$: positive matrices $X=Y^*Y$ with entries in $S$ go to positive matrices $Z^*Z$.
--   5. **Finite index** $[M:N]<\infty$ (Jones–Kosaki–Longo, p. 5): some faithful normal conditional expectation $E:M\to N$ has finite Kosaki index, i.e. $E-\lambda\,\mathrm{id}$ is completely positive on $M$ for some $\lambda>0$ (Pimsner–Popa inequality, Baillet–Denizeau–Havet).
--
--   **Formalization Note** The Kosaki index $\mathrm{Ind}\,E=E^{-1}(1)$ needs operator-valued weights and spatial derivatives, which are absent from Mathlib; its finiteness is encoded through the Pimsner–Popa / Baillet–Denizeau–Havet characterization (Ind $E<\infty$ iff $E\ge\lambda\,\mathrm{id}$ in the completely positive order), which is not Haagerup's criterion used in the paper's proof. This is declared as a `reading` in Proposition 20.
-- source:
--   arXiv:2608.10783v1, pp. 5, 16-20 (tensor products in Lemmas 15, 16 and Proposition 14; index Eq. (8), p. 5)

import Mathlib
import Definitions.hex_c2.hex_02.Def_SteeringCondExp_Operators

/-!
Hilbert tensor products `H₀ ⊗ H₁`, elementary tensor operators `x ⊗ y`, the von Neumann tensor
product `M ⊗̄ B(K)`, compressions to a closed subspace, and finite Jones–Kosaki–Longo index
(van Luijk, Marrakchi, Osborne, Stottmeister, Wilming, arXiv:2608.10783v1, pp. 5, 16-20).

Conventions.
* A Hilbert tensor product of `H₀` and `H₁` is a Hilbert space `L` with a bounded bilinear map
  `τ : H₀ × H₁ → L`, `τ(a, b) = a ⊗ b`, such that `⟨a ⊗ b, c ⊗ d⟩ = ⟨a, c⟩⟨b, d⟩` and the
  elementary tensors span a dense subspace. This is the universal property of `H₀ ⊗ H₁`: any two
  are identified by a unique unitary carrying `a ⊗ b` to `a ⊗ b`. A "tensor product decomposition
  `H = H₀ ⊗ H₁`" (Lemma 16, Proposition 14, where the paper suppresses the unitary `V`) is such a
  `τ` with values in `H` itself.
* `x ⊗ y` is any operator `T` on `L` with `T(a ⊗ b) = x a ⊗ y b` (it exists and is unique).
* `M ⊗̄ B(K)` on `H ⊗ K` is the commutant of `M′ ⊗ 1` (commutation theorem
  `(M ⊗̄ B(K))′ = M′ ⊗ 1`), and `N ⊗ 1 = {n ⊗ 1 : n ∈ N}`.
* Finite index `[M : N] < ∞` of a subfactor `N ⊂ M` (Jones–Kosaki–Longo [22, 48-52]): there is
  a faithful normal conditional expectation `E : M → N` of finite Kosaki index, which by the
  Pimsner–Popa / Baillet–Denizeau–Havet characterization means that `E − λ·id` is completely
  positive on `M` for some `λ > 0`.
-/

namespace SteeringCondExp

open scoped InnerProductSpace ComplexOrder

noncomputable section

section Tensor

variable {H₀ H₁ L : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- `τ(a, b) = a ⊗ b` exhibits `L` as the Hilbert tensor product `H₀ ⊗ H₁`. -/
structure IsHilbertTensor (τ : H₀ →L[ℂ] H₁ →L[ℂ] L) : Prop where
  inner_tmul : ∀ a b c d, ⟪τ a b, τ c d⟫_ℂ = ⟪a, c⟫_ℂ * ⟪b, d⟫_ℂ
  dense_span : Dense ((Submodule.span ℂ (Set.range fun p : H₀ × H₁ => τ p.1 p.2) : Submodule ℂ L) :
    Set L)

/-- `T = x ⊗ y` on `L = H₀ ⊗ H₁`: `T(a ⊗ b) = x a ⊗ y b` for all `a, b`. -/
def IsTensorOp (τ : H₀ →L[ℂ] H₁ →L[ℂ] L) (x : H₀ →L[ℂ] H₀) (y : H₁ →L[ℂ] H₁) (T : L →L[ℂ] L) :
    Prop :=
  ∀ a b, T (τ a b) = τ (x a) (y b)

/-- `S ⊗ 1 = {x ⊗ 1 : x ∈ S}` on `L = H₀ ⊗ H₁`. -/
def ampSet (τ : H₀ →L[ℂ] H₁ →L[ℂ] L) (S : Set (H₀ →L[ℂ] H₀)) : Set (L →L[ℂ] L) :=
  {T | ∃ x ∈ S, IsTensorOp τ x 1 T}

/-- The von Neumann tensor product `M ⊗̄ B(H₁) = (M′ ⊗ 1)′` on `L = H₀ ⊗ H₁`. -/
def vnTensorFull (τ : H₀ →L[ℂ] H₁ →L[ℂ] L) (M : Set (H₀ →L[ℂ] H₀)) : Set (L →L[ℂ] L) :=
  {T | ∀ S ∈ ampSet τ (Set.centralizer M), T * S = S * T}

end Tensor

section Compress

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The compression of `X ∈ B(H)` to the closed subspace `K = pH`, as an operator on `K`
(`pXp` regarded on `pH`). -/
def compress (K : Submodule ℂ H) [K.HasOrthogonalProjection] (X : H →L[ℂ] H) : K →L[ℂ] K :=
  K.orthogonalProjectionOnto ∘L X ∘L K.subtypeL

/-- An operator `Y` on `K = pH` regarded as the operator `pYp` on `H`. -/
def lift (K : Submodule ℂ H) [K.HasOrthogonalProjection] (Y : K →L[ℂ] K) : H →L[ℂ] H :=
  K.subtypeL ∘L Y ∘L K.orthogonalProjectionOnto

end Compress

section Index

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Complete positivity on `S ⊆ B(H)` of a map `Φ`: every positive matrix `X = Y^* Y` with
entries in `S` is mapped entrywise to a positive matrix `Z^* Z`. -/
def IsCPOn (S : Set (H →L[ℂ] H)) (Φ : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∀ (n : ℕ) (X : Matrix (Fin n) (Fin n) (H →L[ℂ] H)), (∀ i j, X i j ∈ S) →
    (∃ Y : Matrix (Fin n) (Fin n) (H →L[ℂ] H), X = Y.conjTranspose * Y) →
      ∃ Z : Matrix (Fin n) (Fin n) (H →L[ℂ] H), X.map Φ = Z.conjTranspose * Z

/-- `[M : N] < ∞` (Jones–Kosaki–Longo index, p. 5, Eq. (8)): some faithful normal conditional
expectation `E : M → N` has finite Kosaki index, i.e. (Pimsner–Popa inequality in the form of
Baillet–Denizeau–Havet) `E − λ·id` is completely positive on `M` for some `λ > 0`. -/
def HasFiniteIndex (N M : VonNeumannAlgebra H) : Prop :=
  ∃ E : (H →L[ℂ] H) → (H →L[ℂ] H), IsNormalCondExp M N E ∧ IsFaithfulOn M E ∧
    ∃ c : ℝ, 0 < c ∧ IsCPOn M (fun x => E x - (c : ℂ) • x)

end Index

end

end SteeringCondExp


