-- Prove2me | Definitions.hex_c8.hex_fa.Def_BipartiteQS_Semigroup_Invariants
-- name    : BipartiteQS_Semigroup_Invariants
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:58:09.958583+00:00
-- url     : https://prove2.me/theorems/c8fa20af-2edb-58a1-8a9d-0d2c3c2726f9
-- title:
--   $\mathrm{hom}_G(V,W)$, the vector $\sum_i\langle e_i|\otimes|e_i\rangle$, the map $A\mapsto[\mathbb 1\otimes A]|\psi\rangle$, decompositions $U\cong\bigoplus_\alpha m_\alpha U_\alpha$
-- statement:
--   Let $G$ be a group and let $V$, $W$ be representations of $G$ on complex vector spaces.
--
--   - **Dual representation** (Definition 2.2, pp. 33–34): $V^\star(g)=V(g^{-1})^T$ on $V^\star$, i.e. $V^\star(g)\langle w|=\langle w|\circ V(g^{-1})$ (Mathlib's `Representation.dual`). Tensor products $V\otimes W$ carry $g\mapsto V(g)\otimes W(g)$.
--   - **Invariants** (Definition 2.3, p. 34): $V^G=\{|v\rangle : V(g)|v\rangle=|v\rangle\ \forall g\}$, and $\hom_G(V,W):=\hom(V,W)^G=\{A : W(g)AV(g^{-1})=A\ \forall g\}$, the invariants of the representation $g:A\mapsto W(g)AV(g^{-1})$ on $\hom(V,W)$ (p. 34).
--   - **Canonical vector** (proof of Lemma 2.1, Corollary 2.4): for a basis $|e_i\rangle$ of $V$ with dual functionals $\langle e_i|$, $|\psi\rangle=\sum_i\langle e_i|\otimes|e_i\rangle\in V^\star\otimes V$, and the map $A\mapsto[\mathbb 1\otimes A]|\psi\rangle=\sum_i\langle e_i|\otimes A|e_i\rangle$ from $\hom(V,W)$ to $V^\star\otimes W$.
--   - **Decomposition** (Theorem 2.6): a representation $U$ decomposes as $U\cong\bigoplus_\alpha m_\alpha U_\alpha$ when there is a linear isomorphism $\Phi:U\to\bigoplus_\alpha U_\alpha^{\oplus m_\alpha}$ with $\Phi(U(g)u)_{\alpha,j}=U_\alpha(g)\Phi(u)_{\alpha,j}$.
--
--   **Formalization Note** $U_\alpha^{\oplus m_\alpha}$ is written as functions `Fin (m α) → W α`.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, §2.2.1, Definitions 2.2–2.3, pp. 33–35

import Mathlib

set_option autoImplicit false

/-!
# Dual representations, invariants, `hom_G(V, W)` and the canonical vector `∑ᵢ ⟨eᵢ| ⊗ |eᵢ⟩`

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, §2.2.1, pp. 33–35 (Definitions 2.2–2.3, Lemma 2.1, Corollaries 2.4–2.5,
Theorem 2.6).

Conventions.
* A representation of a group `G` is a `Representation ℂ G V` on a finite-dimensional complex
  vector space `V` (p. x); `V⋆ = Module.Dual ℂ V`.
* The **dual representation** of Definition 2.2 is Mathlib's `Representation.dual`:
  `V⋆(g) ⟨w| = ⟨w| ∘ V(g⁻¹)`, i.e. `V⋆(g) = V(g⁻¹)ᵀ` (p. 34).
* The tensor product representation `V ⊗ W`, `g ↦ V(g) ⊗ W(g)`, is `Representation.tprod`.
* The representation of `G` on `hom(V, W)`, `g : A ↦ W(g) A V(g⁻¹)` (p. 34), is
  `Representation.linHom`.
* The `G`-invariant subspace `V^G = {v | V(g) v = v ∀ g}` of Definition 2.3 is
  `Representation.invariants`.
-/

namespace BipartiteQS.Semigroup

open scoped TensorProduct

variable {G : Type} [Group G]

/-- `hom_G(V, W) := hom(V, W)^G = {A ∈ hom(V, W) | W(g) A V(g⁻¹) = A ∀ g ∈ G}`
(Definition 2.3, p. 34): the `G`-invariant homomorphisms from `V` to `W`. -/
noncomputable def homG {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) : Submodule ℂ (V →ₗ[ℂ] W) :=
  (Representation.linHom ρ σ).invariants

/-- The vector `|ψ⟩ = ∑ᵢ ⟨eᵢ| ⊗ |eᵢ⟩ ∈ V⋆ ⊗ V` of a basis `|eᵢ⟩` of `V` (proof of Lemma 2.1,
p. 33; Corollary 2.4, p. 34), where `⟨eᵢ|` is the dual basis functional. -/
noncomputable def canonicalVec {V : Type} [AddCommGroup V] [Module ℂ V]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V) : Module.Dual ℂ V ⊗[ℂ] V :=
  ∑ i, b.coord i ⊗ₜ[ℂ] b i

/-- The map `A ↦ [𝟙 ⊗ A] |ψ⟩ = ∑ᵢ ⟨eᵢ| ⊗ A|eᵢ⟩` from `hom(V, W)` to `V⋆ ⊗ W` (proof of
Lemma 2.1, p. 33). -/
noncomputable def homToTensor {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ V) (A : V →ₗ[ℂ] W) :
    Module.Dual ℂ V ⊗[ℂ] W :=
  ∑ i, b.coord i ⊗ₜ[ℂ] A (b i)

/-- A decomposition `U ≅ ⊕_α m_α U_α` of a representation `ρ` of `G` on `U` into the
representations `σ α` on `W α` with multiplicities `m α` (Theorem 2.6, p. 35): a linear
isomorphism `Φ : U ≃ ⊕_α (U_α)^{⊕ m_α}` (written `∀ α, Fin (m α) → W α`) intertwining `ρ` with
the direct sum of the `σ α`. -/
def IsDecomposition {U : Type} [AddCommGroup U] [Module ℂ U] (ρ : Representation ℂ G U)
    {A : Type} (W : A → Type) [∀ α, AddCommGroup (W α)] [∀ α, Module ℂ (W α)]
    (σ : ∀ α, Representation ℂ G (W α)) (m : A → ℕ) : Prop :=
  ∃ Φ : U ≃ₗ[ℂ] (∀ α, Fin (m α) → W α),
    ∀ (g : G) (u : U) (α : A) (j : Fin (m α)), Φ (ρ g u) α j = σ α g (Φ u α j)

end BipartiteQS.Semigroup


