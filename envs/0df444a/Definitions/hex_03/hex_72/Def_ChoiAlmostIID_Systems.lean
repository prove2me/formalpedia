-- Prove2me | Definitions.hex_03.hex_72.Def_ChoiAlmostIID_Systems
-- name    : ChoiAlmostIID_Systems
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:18.394818+00:00
-- url     : https://prove2.me/theorems/03729602-2d30-5b9c-b85a-635fe559bc38
-- title:
--   Systems, channels, tensor powers, normalized Choi state, normalized HS product and vectorization, Stinespring isometries, extensions, covariance, diamond norm
-- statement:
--   Systems are $\mathbb C^a$ for finite index types; $A^n$ is indexed by $\mathrm{Fin}\,n\to a$ and composite sites $(BE)^n$ by $\mathrm{Fin}\,n\to b\times e$ (the paper's $B^nE^n$ after its site-wise grouping).
--
--   * $\mathrm{CPTP}(A,B)$: maps on matrices with a Choi–Kraus decomposition (the published `WildeQIT.QChannel`).
--   * $U^\pi$: the unitary permuting the $n$ tensor factors, $(U^\pi v)(x)=v(x\circ\pi)$; on composite sites it permutes the pairs simultaneously.
--   * Tensor powers of operators, vectors and maps ($\Phi^{\otimes n}$ defined on matrix units), the tensor product of two maps, and the splitting of $n=p+q$ sites into the first $p$ and the last $q$.
--   * Normalized Choi state $J(\Phi)=(\Phi\otimes\mathrm{id})(|\Omega\rangle\langle\Omega|)$, $|\Omega\rangle=d_A^{-1/2}\sum_i|i\rangle|i\rangle$ (4), on $BA'$; for $\mathcal N:\mathcal L(A^n)\to\mathcal L(B^n)$, $J(\mathcal N)$ regrouped site-wise as a state on $(BA')^{\otimes n}$ (Definition 2).
--   * $\langle X,Y\rangle_{\mathrm{nHS}}=d_A^{-1}\mathrm{Tr}(X^\dagger Y)$ on $\mathcal L(A,C)$, orthonormal families and orthonormal bases of a subspace for it.
--   * Normalized vectorization $|X\rangle\rangle=(X\otimes1)|\Omega\rangle^{\otimes k}$ (10), regrouped site-wise as a vector on $(CA')^{\otimes k}$.
--   * Stinespring isometry $V\in\mathcal L(A,BE)$: $V^\dagger V=1$, $\Phi(X)=\mathrm{Tr}_E VXV^\dagger$; minimal when $d_E=\operatorname{rank}J(\Phi)$.
--   * Channel extension $\mathrm{Tr}_{E^n}\circ\mathcal N_{A^n\to B^nE^n}=\mathcal N$; permutation covariance (23).
--   * Diamond norm (unhalved) $\|\Psi\|_\diamond=\sup_n\sup_\rho\|(\mathrm{id}_{R_n}\otimes\Psi)(\rho)\|_1$ over density operators on $R_nA$; the paper's $\varepsilon_\diamond$ is half of it.
--
--   **Formalization Note** The published `WildeQIT.diamondNorm` is the same quantity for two Kraus channels; it is not imported because the statements need the norm of composites such as $\mathcal R\circ\mathcal M\circ\mathrm{Ad}_U-\mathrm{id}$, which are maps, not bundled Kraus families. The real supremum is over a nonempty set (systems are nonempty) bounded by $2$ for every difference of channels, so it is not a junk value where the statements use it.
-- source:
--   arXiv:2610.00442v1, Section 2, Eq. (4), pp. 5-6; Eq. (10), p. 7; Proposition 1, Eq. (23), p. 9; Corollary 1, p. 11; Definition 5, p. 24

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

open Matrix
open scoped ComplexOrder

namespace ChoiAlmostIID

/-!
# Finite-dimensional systems, channels, tensor powers, Choi states, vectorization, diamond norm

Ye, Bergh, Datta, *Robust classical and quantum communication over almost-iid channels*,
arXiv:2610.00442v1, Section 2 (pp. 5-6), Eq. (4), Eq. (10) (p. 7), Proposition 1 (p. 9),
Corollary 1 (p. 11), Definition 5 (p. 24).

Conventions.
* A finite-dimensional system `A` is `ℂ^a` for a finite type `a`; operators are `Matrix a a ℂ`,
  linear maps `ℒ(A, C)` are `Matrix c a ℂ`, vectors are `a → ℂ`.
* The `n`-fold system `A^n` is `ℂ^(Fin n → a)`; site `i` is the `i`-th coordinate. A system of
  composite sites `(B E)^n` is `ℂ^(Fin n → b × e)`; this is the paper's `B^n E^n` after the fixed
  site-wise regrouping `(Fin n → b × e) ≃ (Fin n → b) × (Fin n → e)`, under which `Tr_{E^n}` is
  `trEn` below.
* A map `f : Matrix a a ℂ → Matrix b b ℂ` is a channel (`CPTP(A, B)`) when it has a Choi-Kraus
  form, i.e. equals the action of a published `WildeQIT.QChannel` (finite Kraus family with
  `Σ Kᵢ† Kᵢ = 1`); by the Choi-Kraus theorem these are exactly the linear CPTP maps.
-/

variable {a b c e q : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype e] [DecidableEq e] [Fintype q] [DecidableEq q]

/-- A map on operators (a superoperator) `ℒ(A) → ℒ(B)`. -/
abbrev SupOp (a b : Type) := Matrix a a ℂ → Matrix b b ℂ

/-- Section 2, p. 5: `f ∈ CPTP(A, B)`, a completely positive trace-preserving linear map, given
by a Choi-Kraus decomposition (the published `WildeQIT.QChannel`). -/
def IsCPTP (f : SupOp a b) : Prop :=
  ∃ N : WildeQIT.QChannel a b, ∀ X, f X = N.apply X

/-- A unit vector `|ψ⟩` (a pure state vector): `⟨ψ|ψ⟩ = 1`. -/
def IsUnitVec {α : Type} [Fintype α] (v : α → ℂ) : Prop :=
  star v ⬝ᵥ v = 1

/-- The rank-one operator `|ψ⟩⟨φ|`. -/
def ketBra {α β : Type} (v : α → ℂ) (w : β → ℂ) : Matrix α β ℂ :=
  Matrix.vecMulVec v (star w)

/-- `V ∈ ℒ(A, C)` is an isometry: `V† V = 1_A`. -/
def IsIsometry (V : Matrix c a ℂ) : Prop :=
  Vᴴ * V = 1

/-- Partial trace over the composite-site environments, `Tr_{E^n} : ℒ((C E)^n) → ℒ(C^n)`,
`(Tr_{E^n} X)_{x,y} = Σ_z X_{(x,z),(y,z)}` with `(x, z)` the site-wise pairing. -/
def trEn {n : ℕ} (X : Matrix (Fin n → c × e) (Fin n → c × e) ℂ) :
    Matrix (Fin n → c) (Fin n → c) ℂ :=
  Matrix.of fun x y => ∑ z : Fin n → e, X (fun i => (x i, z i)) (fun i => (y i, z i))

/-- Section 2, p. 5: the unitary `U^π` on `C^{⊗n}` permuting the `n` tensor factors,
`(U^π v)(x) = v(x ∘ π)`. On composite sites `Fin n → b × e` it permutes the composite systems
simultaneously. -/
def permMat {n : ℕ} (π : Equiv.Perm (Fin n)) : Matrix (Fin n → c) (Fin n → c) ℂ :=
  Matrix.of fun x y => if y = x ∘ π then 1 else 0

/-- The tensor product `⊗ᵢ Mᵢ` of operators `Mᵢ ∈ ℒ(A, C)` on the `n` sites. -/
def piTensor {n : ℕ} (M : Fin n → Matrix c a ℂ) : Matrix (Fin n → c) (Fin n → a) ℂ :=
  Matrix.of fun y x => ∏ i, M i (y i) (x i)

/-- The tensor product `⊗ᵢ |vᵢ⟩` of vectors on the `n` sites. -/
def piTensorVec {n : ℕ} (v : Fin n → a → ℂ) : (Fin n → a) → ℂ :=
  fun x => ∏ i, v i (x i)

/-- The tensor power `ρ^{⊗n}` of an operator. -/
def tensorPow (n : ℕ) (M : Matrix c a ℂ) : Matrix (Fin n → c) (Fin n → a) ℂ :=
  piTensor fun _ => M

/-- The tensor power `Φ^{⊗n} : ℒ(A^n) → ℒ(B^n)` of a map, defined on the matrix-unit basis:
`Φ^{⊗n}(X) = Σ_{x,x'} X_{x x'} ⊗ᵢ Φ(|xᵢ⟩⟨x'ᵢ|)` (the linear extension of
`⊗ᵢ Xᵢ ↦ ⊗ᵢ Φ(Xᵢ)`). -/
def tensorPowMap (f : SupOp a b) (n : ℕ) : SupOp (Fin n → a) (Fin n → b) :=
  fun X => ∑ x : Fin n → a, ∑ x' : Fin n → a,
    X x x' • piTensor (fun i => f (Matrix.single (x i) (x' i) 1))

/-- The tensor product `f ⊗ g` of two maps, defined on the matrix-unit basis. -/
def tensorMap {a₁ a₂ b₁ b₂ : Type} [Fintype a₁] [DecidableEq a₁] [Fintype a₂] [DecidableEq a₂]
    (f : SupOp a₁ b₁) (g : SupOp a₂ b₂) : SupOp (a₁ × a₂) (b₁ × b₂) :=
  fun X => ∑ x : a₁ × a₂, ∑ x' : a₁ × a₂,
    X x x' • Matrix.kroneckerMap (· * ·) (f (Matrix.single x.1 x'.1 1))
      (g (Matrix.single x.2 x'.2 1))

/-- The fixed splitting of `n = p + q` sites into the first `p` and the last `q` sites,
`(Fin n → a) ≃ (Fin p → a) × (Fin q → a)` (via `Fin n ≃ Fin p ⊕ Fin q`, `i ↦ i` for `i < p`,
`p + j ↦ j`). -/
def splitAt {n p q : ℕ} (h : n = p + q) (a : Type) : (Fin n → a) ≃ (Fin p → a) × (Fin q → a) :=
  (Equiv.arrowCongr ((finCongr h).trans finSumFinEquiv.symm) (Equiv.refl a)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

/-- Conjugation by a site permutation, `𝒰^π(X) = U^π X U^{π†}`. -/
def permConj {n : ℕ} (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n → c) (Fin n → c) ℂ) :
    Matrix (Fin n → c) (Fin n → c) ℂ :=
  permMat π * X * (permMat π)ᴴ

/-- Eq. (4), p. 5: the **normalized Choi state** `J(Φ) = (Φ ⊗ id_{A'})(|Ω⟩⟨Ω|)` with
`|Ω⟩ = d_A^{-1/2} Σᵢ |i⟩|i⟩` in the fixed (standard) basis, as an operator on `B A'`:
`J(Φ)_{(y,i),(y',j)} = d_A⁻¹ Φ(|i⟩⟨j|)_{y y'}`. -/
noncomputable def choi (f : SupOp a b) : Matrix (b × a) (b × a) ℂ :=
  Matrix.of fun p p' => ((Fintype.card a : ℂ))⁻¹ * f (Matrix.single p.2 p'.2 1) p.1 p'.1

/-- Definition 2, p. 6: the normalized Choi state `J(𝒩)` of `𝒩 : ℒ(A^n) → ℒ(B^n)`, initially a
state on `B^n A'^n`, regarded as a state on `(B A')^{⊗n}` by grouping `Bᵢ` with `A'ᵢ`:
`J(𝒩)_{z,w} = d_A^{-n} 𝒩(|z_{A'}⟩⟨w_{A'}|)_{z_B, w_B}`. -/
noncomputable def choiSites {n : ℕ} (f : SupOp (Fin n → a) (Fin n → b)) :
    Matrix (Fin n → b × a) (Fin n → b × a) ℂ :=
  Matrix.of fun z w => ((Fintype.card (Fin n → a) : ℂ))⁻¹ *
    f (Matrix.single (fun i => (z i).2) (fun i => (w i).2) 1) (fun i => (z i).1) (fun i => (w i).1)

/-- Section 2, p. 5: the **normalized Hilbert-Schmidt inner product** on `ℒ(A, C)`,
`⟨X, Y⟩_nHS = d_A⁻¹ Tr(X† Y)` (for `A = A^n` this is `d_A^{-n} Tr(X†Y)`). -/
noncomputable def nHS {α γ : Type} [Fintype α] [Fintype γ] (X Y : Matrix γ α ℂ) : ℂ :=
  ((Fintype.card α : ℂ))⁻¹ * Matrix.trace (Xᴴ * Y)

/-- A family `K : 𝒯 → ℒ(A, C)` is orthonormal for `⟨·,·⟩_nHS`. -/
def NHSOrthonormal {T α γ : Type} [Fintype α] [Fintype γ] [DecidableEq T]
    (K : T → Matrix γ α ℂ) : Prop :=
  ∀ t t', nHS (K t) (K t') = if t = t' then 1 else 0

/-- An `⟨·,·⟩_nHS`-orthonormal basis `{K_t}` of a subspace `W ⊆ ℒ(A, C)`: orthonormal, and its
span is `W`. -/
def IsNHSOrthonormalBasis {T α γ : Type} [Fintype α] [Fintype γ] [DecidableEq T]
    (K : T → Matrix γ α ℂ) (W : Submodule ℂ (Matrix γ α ℂ)) : Prop :=
  NHSOrthonormal K ∧ Submodule.span ℂ (Set.range K) = W

/-- Eq. (10), p. 7 (`k = 1`): the normalized vectorization `|V⟩⟩_{CA'} = (V ⊗ 1)|Ω⟩`,
`|V⟩⟩_{(y,x)} = d_A^{-1/2} V_{y x}`. -/
noncomputable def vec1 (V : Matrix c a ℂ) : c × a → ℂ :=
  fun p => ((Real.sqrt (Fintype.card a) : ℂ))⁻¹ * V p.1 p.2

/-- Eq. (10), p. 7: the normalized vectorization `|X⟩⟩ = (X ⊗ 1_{A'^k})|Ω⟩^{⊗k}` of
`X ∈ ℒ(A^k, C^k)`, a vector on `C^k A'^k` regrouped site-wise as `(C A')^{⊗k}`:
`|X⟩⟩_z = d_A^{-k/2} X_{z_C, z_{A'}}`. -/
noncomputable def vecSites {k : ℕ} (X : Matrix (Fin k → c) (Fin k → a) ℂ) :
    (Fin k → c × a) → ℂ :=
  fun z => ((Real.sqrt (Fintype.card (Fin k → a)) : ℂ))⁻¹ * X (fun i => (z i).1) (fun i => (z i).2)

/-- Section 2 and Proposition 1, p. 9: `V ∈ ℒ(A, B E)` is a **Stinespring isometry** for `Φ`:
`V† V = 1_A` and `Φ(X) = Tr_E(V X V†)` for all `X`. -/
def IsStinespring (f : SupOp a b) (V : Matrix (b × e) a ℂ) : Prop :=
  IsIsometry V ∧ ∀ X, f X = WildeQIT.partialTraceRight (V * X * Vᴴ)

/-- Corollary 1, Eq. (40), p. 11 and Appendix A: a **minimal** Stinespring isometry: its
environment dimension equals the Choi rank, `d_E = rank J(Φ)`. -/
def IsMinimalStinespring (f : SupOp a b) (V : Matrix (b × e) a ℂ) : Prop :=
  IsStinespring f V ∧ Fintype.card e = (choi f).rank

/-- Section 2, p. 5: `𝒩_{A^n → B^n E^n}` is an **extension** of `𝒩_{A^n → B^n}`:
`Tr_{E^n} ∘ 𝒩_{A^n → B^n E^n} = 𝒩_{A^n → B^n}`. -/
def IsChannelExtension {n : ℕ} (Next : SupOp (Fin n → a) (Fin n → b × e))
    (N : SupOp (Fin n → a) (Fin n → b)) : Prop :=
  ∀ X, trEn (Next X) = N X

/-- Proposition 1 (i), Eq. (23), p. 9: **permutation covariance**,
`𝒩(U^π_{A^n} X U^{π†}_{A^n}) = U^π_{B^nE^n} 𝒩(X) U^{π†}_{B^nE^n}` for every `π ∈ S_n` and every
`X`, where `U^π_{B^nE^n}` permutes the composite sites `Bᵢ Eᵢ` simultaneously. -/
def IsPermCovariant {n : ℕ} (Next : SupOp (Fin n → a) (Fin n → c)) : Prop :=
  ∀ (π : Equiv.Perm (Fin n)) (X : Matrix (Fin n → a) (Fin n → a) ℂ),
    Next (permConj π X) = permConj π (Next X)

/-- The identity channel `id`. -/
def idMap : SupOp a a := fun X => X

/-- Conjugation by an operator, `Ad_U(X) = U X U†`. -/
def adMap (U : Matrix c a ℂ) : SupOp a c := fun X => U * X * Uᴴ

/-- The extension `id_{R} ⊗ Ψ` of a map to a reference system `Fin n` (reference first),
acting blockwise: `((id ⊗ Ψ)(X))_{(i,y),(j,y')} = Ψ(X_{i·, j·})_{y y'}`. For a Kraus map this is
`Σₗ (1 ⊗ Kₗ) X (1 ⊗ Kₗ)†`, the published `WildeQIT.QChannel.tensorIdApply`. -/
def idTensor (n : ℕ) (Ψ : SupOp a b) (X : Matrix (Fin n × a) (Fin n × a) ℂ) :
    Matrix (Fin n × b) (Fin n × b) ℂ :=
  Matrix.of fun p p' => Ψ (Matrix.of fun x y => X (p.1, x) (p'.1, y)) p.2 p'.2

/-- The (unhalved) **diamond norm** `‖Ψ‖_⋄ = sup_n sup_ρ ‖(id_{R_n} ⊗ Ψ)(ρ)‖₁`, supremum over all
reference dimensions `n` and all density operators `ρ` on `R_n A`, with the published trace norm.
For `Ψ = 𝒩 − ℳ` with channels `𝒩, ℳ` this is the published `WildeQIT.diamondNorm 𝒩 ℳ`; the set
is nonempty (`a` nonempty) and bounded by `2`, so the real supremum is not a junk value. The
paper's transmission error uses `½‖·‖_⋄` (Eq. (135)), written explicitly at each use. -/
noncomputable def diamondNorm (Ψ : SupOp a b) : ℝ :=
  sSup {x : ℝ | ∃ (n : ℕ) (ρ : Matrix (Fin n × a) (Fin n × a) ℂ),
    WildeQIT.IsDensityOperator ρ ∧ x = WildeQIT.traceNorm (idTensor n Ψ ρ)}

end ChoiAlmostIID


