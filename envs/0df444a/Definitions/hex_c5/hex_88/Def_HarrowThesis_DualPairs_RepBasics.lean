-- Prove2me | Definitions.hex_c5.hex_88.Def_HarrowThesis_DualPairs_RepBasics
-- name    : HarrowThesis_DualPairs_RepBasics
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:11:06.114221+00:00
-- url     : https://prove2.me/theorems/c5880b08-d40a-55fa-8cfa-b4fd31033150
-- title:
--   Unitary representations, irreducibility, equivalence, Hom(V₁,V₂)^G, the canonical map of (5.3), multiplicities m_{µν} and double commutants (§5.2.1, §5.4)
-- statement:
--   Representations are complex, finite dimensional and unitary (p. 116). A representation $R$ of $G$ on an inner product space is **unitary** if every $R(g)$ preserves the inner product. A family of operators $(f_x)_{x\in X}$ on $M$ is **irreducible** if $M\ne\{0\}$ and the only subspaces invariant under every $f_x$ are $\{0\}$ and $M$; two families on $M$, $N$ are **equivalent** if an invertible linear map $e:M\to N$ satisfies $e f_x=g_x e$ for all $x$ (p. 116: $\mathrm{Hom}(V_1,V_2)^G$ contains an invertible map). $\mathrm{Hom}(V_1,V_2)^G$ is the space of $G$-invariant vectors of $\mathrm{Hom}(V_1,V_2)$ under $M\mapsto R_2(g)MR_1(g)^{-1}$.
--
--   A family $(r_i,U_i)_{i\in\iota}$ is a **complete set of inequivalent irreps** $\hat G$ (p. 117) if each $r_i$ is a unitary irrep on a finite-dimensional inner product space, $r_i\simeq r_j$ only for $i=j$, and every unitary irrep of $G$ is equivalent to some $r_i$. The **canonical map** of Eq. (5.3) is $\varphi:\bigoplus_i U_i\otimes\mathrm{Hom}(U_i,V)^G\to V$, $\varphi(a\otimes f)=f(a)$.
--
--   For groups $G$, $K$ and a representation $(\gamma,Y)$ of $G\times K$, the irrep $\rho\otimes\sigma$ of $G\times K$ acts by $(g,k)\mapsto\rho(g)\otimes\sigma(k)$, and the **multiplicity** $m_{\rho,\sigma}$ of $\rho\otimes\sigma$ in $Y$ (Eq. (5.24)) is $\dim\mathrm{Hom}(U\otimes V,Y)^{G\times K}$ (Eqs. (5.3)–(5.4)). **Condition (1)** of Proposition 5.1: every $m_{\rho,\sigma}\le1$ for unitary irreps $\rho,\sigma$; if $m_{\rho,\sigma}\ne0\ne m_{\rho,\sigma'}$ then $\sigma\simeq\sigma'$; if $m_{\rho,\sigma}\ne0\ne m_{\rho',\sigma}$ then $\rho\simeq\rho'$. **Condition (2)** for operator sets $S,T\subseteq\mathrm{End}(Y)$: $\operatorname{span}T$ is the commutant $\{x:[x,a]=0\ \forall a\in\operatorname{span}S\}$ of $\operatorname{span}S$ and vice versa.
--
--   **Formalization Note.** Representations are Mathlib `Representation ℂ G V`. The test irreps in condition (1) and in $\hat G$ range over unitary irreps on finite-dimensional complex inner product spaces in `Type`; every finite-dimensional representation has a copy there, and multiplicities and equivalence are invariant under equivalence, so this is the same as quantifying over a fixed $\hat G$, $\hat K$. "At most one nonzero $m_{\mu,\nu}$ for each $\mu$" is "any two $\nu$ with nonzero multiplicity are equivalent".
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, §5.2.1, pp. 116–117 (Eqs. (5.1)–(5.4)); §5.4, Eq. (5.24) and Proposition 5.1, pp. 123–124

import Mathlib

/-!
# Unitary representations, irreducibility, equivalence, `Hom(V₁, V₂)^G`, isotypic multiplicities
# and double commutants — Harrow, arXiv:quant-ph/0512255v1, §5.2.1 (pp. 116–117) and §5.4 (pp. 123–124)

p. 116: "A representation of a group G is a vector space V together with a homomorphism from G to
End(V) … If R(g) is a unitary operator for all g, then we say R is a unitary representation. …
we will always consider complex finite dimensional, unitary representations."
"For any two vector spaces V₁ and V₂ … the canonical action of G on Hom(V₁, V₂) is given by the
map from M to R₂(g) M R₁(g)⁻¹ … Of particular interest is the space Hom(V₁, V₂)^G … If
Hom(V₁, V₂)^G contains any invertible maps (or equivalently, any unitary maps) then we say that
(R₁, V₁) and (R₂, V₂) are equivalent."
"We say a representation (R, V) is irreducible … if the only subspaces of V which are invariant
under R are the empty subspace {0} and the entire space V."
p. 117: "Let Ĝ be a complete set of inequivalent irreps of G."; Eq. (5.3)
`V ≅_G ⊕_{λ∈Ĝ} V_λ ⊗ Hom(V_λ, V)^G`; the canonical map is `φ(a ⊗ f) = f(a)`; (5.4) defines a
multiplicity as `dim Hom(V_λ, ·)^G`.
pp. 123–124: irreps of `G × K` are `ρ_µ ⊗ σ_ν`; `(γ, Y)` has isotypic decomposition (5.24) with
multiplicities `m_{µ,ν}`; `A = γ(ℂ[G × {e}])`, `B = γ(ℂ[{e} × K])`; Proposition 5.1 (1) and (2).

Conventions. Representations are Mathlib `Representation ℂ G V` (monoid homomorphisms
`G →* End(V)`), on finite-dimensional complex inner product spaces. Irreducibility and equivalence
are stated for an arbitrary family of operators indexed by a set `X` (`X = G` for a
representation), exactly as on p. 116, so that they also apply to the concrete Schur and Specht
actions of §5.3.
-/

open scoped TensorProduct

namespace HarrowThesis.DualPairs

section Basics

variable {X : Type*}

/-- A representation `R` of `G` on an inner product space is **unitary** (p. 116): every `R g`
preserves the inner product. (Since `R g` is invertible with inverse `R g⁻¹`, it is a unitary.) -/
def IsUnitaryRep {G V : Type*} [Monoid G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (R : Representation ℂ G V) : Prop :=
  ∀ (g : G) (u v : V), inner ℂ (R g u) (R g v) = inner ℂ u v

/-- A family of operators `f x` (`x ∈ X`) on `M` is **irreducible** (p. 116): `M ≠ {0}`, and the
only subspaces invariant under every `f x` are `{0}` and `M`. For a representation `R`, apply it to
`⇑R`. -/
def IsIrreducibleFamily {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : X → Module.End ℂ M) : Prop :=
  Nontrivial M ∧
    ∀ S : Submodule ℂ M, (∀ x, ∀ v ∈ S, f x v ∈ S) → S = ⊥ ∨ S = ⊤

/-- Two families of operators indexed by the same set are **equivalent** (p. 116): some invertible
linear map `e : M → N` intertwines them, `e ∘ f x = g x ∘ e` for every `x` (an invertible element of
`Hom(M, N)^X`). -/
def AreEquivalentFamilies {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] (f : X → Module.End ℂ M) (g : X → Module.End ℂ N) : Prop :=
  ∃ e : M ≃ₗ[ℂ] N, ∀ x, e.toLinearMap ∘ₗ f x = g x ∘ₗ e.toLinearMap

/-- A unitary irrep (an element of the thesis's `Ĝ`, up to equivalence). -/
def IsUnitaryIrrep {G V : Type*} [Monoid G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (R : Representation ℂ G V) : Prop :=
  IsUnitaryRep R ∧ IsIrreducibleFamily (X := G) (⇑R)

/-- `Ĝ` (p. 117): the family `(r i, U i)_{i ∈ ι}` is a **complete set of inequivalent irreps** of
`G`: each `r i` is a unitary irrep on a finite-dimensional inner product space, distinct indices give
inequivalent irreps, and every unitary irrep of `G` on a finite-dimensional complex inner product
space is equivalent to some `r i`. -/
def IsCompleteIrrepFamily {G : Type*} [Group G] {ι : Type*} (U : ι → Type)
    [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℂ (U i)]
    (r : ∀ i, Representation ℂ G (U i)) : Prop :=
  (∀ i, IsUnitaryIrrep (r i)) ∧
    (∀ i j, AreEquivalentFamilies (X := G) ⇑(r i) ⇑(r j) → i = j) ∧
    ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
      (σ : Representation ℂ G W), IsUnitaryIrrep σ → ∃ i, AreEquivalentFamilies (X := G) ⇑σ ⇑(r i)

/-- `Hom(V₁, V₂)^G` (p. 116): the `G`-invariant vectors of `Hom(V₁, V₂)` under the canonical action
`M ↦ R₂(g) M R₁(g)⁻¹` (Mathlib's `Representation.linHom`). -/
noncomputable abbrev homInv {G V₁ V₂ : Type*} [Group G] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] (R₁ : Representation ℂ G V₁) (R₂ : Representation ℂ G V₂) :
    Submodule ℂ (V₁ →ₗ[ℂ] V₂) :=
  (Representation.linHom R₁ R₂).invariants

/-- The canonical map of Eq. (5.3) (p. 117), `φ : ⊕_{i} U_i ⊗ Hom(U_i, V)^G → V`,
`φ(a ⊗ f) = f(a)` on the `i`-th summand. -/
noncomputable def isotypicMap {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    (R : Representation ℂ G V) {ι : Type*} [DecidableEq ι] (U : ι → Type*)
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)] (r : ∀ i, Representation ℂ G (U i)) :
    (DirectSum ι fun i => U i ⊗[ℂ] homInv (r i) R) →ₗ[ℂ] V :=
  DirectSum.toModule ℂ ι V fun i =>
    TensorProduct.lift ((LinearMap.applyₗ (R := ℂ) (M := U i) (M₂ := V)).compl₂
      (homInv (r i) R).subtype)

end Basics

section DualPair

variable {G K : Type*} [Group G] [Group K]

/-- The irrep `ρ ⊗ σ` of `G × K` on `U ⊗ V` (p. 123): `(g, k) ↦ ρ(g) ⊗ σ(k)`. -/
noncomputable def outerTensor {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G U) (σ : Representation ℂ K V) :
    Representation ℂ (G × K) (U ⊗[ℂ] V) :=
  Representation.tprod (ρ.comp (MonoidHom.fst G K)) (σ.comp (MonoidHom.snd G K))

/-- The multiplicity `m_{µ,ν}` of `ρ_µ ⊗ σ_ν` in `(γ, Y)` (Eq. (5.24), p. 123), computed as
`dim Hom(U_µ ⊗ V_ν, Y)^{G×K}` (Eqs. (5.3)–(5.4), p. 117). -/
noncomputable def multiplicity {Y U V : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U]
    [Module ℂ U] [AddCommGroup V] [Module ℂ V] (γ : Representation ℂ (G × K) Y)
    (ρ : Representation ℂ G U) (σ : Representation ℂ K V) : ℕ :=
  Module.finrank ℂ (homInv (outerTensor ρ σ) γ)

/-- **Condition (1) of Proposition 5.1** (p. 123): each `m_{µ,ν}` is `0` or `1`, and at most one
`m_{µ,ν}` is nonzero for each `µ` (row condition) and for each `ν` (column condition). The
irreps `µ ∈ Ĝ`, `ν ∈ K̂` range over all unitary irreps on finite-dimensional complex inner product
spaces; "at most one" is up to equivalence. -/
def IsMultiplicityFree {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (γ : Representation ℂ (G × K) Y) : Prop :=
  (∀ (U V : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G U) (σ : Representation ℂ K V),
      IsUnitaryIrrep ρ → IsUnitaryIrrep σ → multiplicity γ ρ σ ≤ 1) ∧
  (∀ (U V V' : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [FiniteDimensional ℂ V']
      (ρ : Representation ℂ G U) (σ : Representation ℂ K V) (σ' : Representation ℂ K V'),
      IsUnitaryIrrep ρ → IsUnitaryIrrep σ → IsUnitaryIrrep σ' →
      multiplicity γ ρ σ ≠ 0 → multiplicity γ ρ σ' ≠ 0 →
      AreEquivalentFamilies (X := K) ⇑σ ⇑σ') ∧
  (∀ (U U' V : Type) [NormedAddCommGroup U] [InnerProductSpace ℂ U] [FiniteDimensional ℂ U]
      [NormedAddCommGroup U'] [InnerProductSpace ℂ U'] [FiniteDimensional ℂ U']
      [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G U) (ρ' : Representation ℂ G U') (σ : Representation ℂ K V),
      IsUnitaryIrrep ρ → IsUnitaryIrrep ρ' → IsUnitaryIrrep σ →
      multiplicity γ ρ σ ≠ 0 → multiplicity γ ρ' σ ≠ 0 →
      AreEquivalentFamilies (X := G) ⇑ρ ⇑ρ')

end DualPair

/-- **Condition (2) of Proposition 5.1** (p. 124): with `A = span S` and `B = span T` (the
algebras `γ(ℂ[·])` generated by the operator sets `S`, `T ⊆ End(Y)`), `B` is the commutant
`{x ∈ End(Y) : [x, a] = 0 ∀ a ∈ A}` of `A`, and `A` is the commutant of `B`. -/
def AreDoubleCommutants {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (S T : Set (Module.End ℂ Y)) : Prop :=
  ((Submodule.span ℂ T : Submodule ℂ (Module.End ℂ Y)) : Set (Module.End ℂ Y)) =
      Set.centralizer ((Submodule.span ℂ S : Submodule ℂ (Module.End ℂ Y)) : Set _) ∧
    ((Submodule.span ℂ S : Submodule ℂ (Module.End ℂ Y)) : Set (Module.End ℂ Y)) =
      Set.centralizer ((Submodule.span ℂ T : Submodule ℂ (Module.End ℂ Y)) : Set _)

end HarrowThesis.DualPairs


