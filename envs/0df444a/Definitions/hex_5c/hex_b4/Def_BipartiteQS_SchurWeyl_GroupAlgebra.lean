-- Prove2me | Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
-- name    : BipartiteQS_SchurWeyl_GroupAlgebra
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:58:01.518037+00:00
-- url     : https://prove2.me/theorems/5cb4dbbc-81b3-5a8a-8465-4252ab4f2135
-- title:
--   Group algebra $\mathcal A(G)$, minimal and minimal central projections, equivalence of projections, characters, the elements $\frac{d_\alpha}{|G|}\chi_\alpha$ and isotypic components
-- statement:
--   Let $G$ be a finite group and $\mathcal A(G)=\mathbb C[G]$ its group algebra, with the convolution product $(a\star b)(x)=\sum_y a(xy^{-1})b(y)$ ((17), p. xxiii). Representations of $G$ are homomorphisms into $GL(V)$ for finite-dimensional complex $V$ (p. xxi), extended linearly to $\mathcal A(G)$ by $V(a)=\sum_g a(g)V(g)$ ((19)).
--
--   - **Projections** (Definition 1.1, p. 4). $p\in\mathcal A(G)$ with $p^2=p$. A projection $p\ne0$ is *minimal* if it cannot be written $p=q+r$ with projections $q\ne0$, $r\ne0$. Projections $p,q$ are *equivalent* if $upv=q$ for some invertible $u,v\in\mathcal A(G)$.
--   - **Central projections** (Definition 1.2, p. 4). $p$ in the centre $\mathcal Z(G)$ with $p^2=p$; minimal central projections are defined as above with central $q,r$.
--   - **Characters** $\chi(g)=\operatorname{Tr}V(g)$ ((23), p. xxiv) and the element $\frac{d_\alpha}{|G|}\chi_\alpha=\sum_g\frac{d_\alpha}{|G|}\chi_\alpha(g)\,g$ of (1.1), $d_\alpha=\dim V_\alpha$.
--   - **Association.** An irreducible representation $\rho$ is associated with $p\in\mathcal A(G)$ if $\rho(p)\neq0$.
--   - **Isotypic component** of type $\sigma$ in $\rho$: the sum of the images of all intertwining maps from $\sigma$ to $\rho$ (the summand $V_\alpha^{\oplus m_\alpha}$ of Corollary 1.4).
--   - **Matrix representations.** A homomorphism $H\to M_n(\mathbb C)$ is regarded as a representation on $\mathbb C^n$.
--
--   **Formalization Note** Irreducibility and equivalence of representations are Mathlib's `Representation.IsIrreducible` and `Representation.Equiv`. Association by $\rho(p)\ne0$ is how the thesis attaches the label $\alpha$ to $p_\alpha$ (proof of Theorem 1.3: $p$ has exactly one nonzero component $p_\alpha$).
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Preliminaries pp. xxi–xxv; Definitions 1.1–1.2, p. 4; Corollary 1.4, p. 5

import Mathlib

set_option autoImplicit false

/-!
# Group algebra, minimal (central) projections, characters and isotypic components

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, Preliminaries pp. xxi–xxv and §1.1.1 (Definitions 1.1–1.2, p. 4).

Conventions.
* `G` is a finite group; the group algebra `A(G)` is Mathlib's `MonoidAlgebra ℂ G`, whose
  product is the convolution `(a ⋆ b)(x) = ∑_y a(x y⁻¹) b(y)` of (17), p. xxiii.
* A representation of `G` is a `Representation ℂ G V` on a finite-dimensional complex space `V`
  (p. xxi); it extends linearly to `A(G)` by `V(a) = ∑_g a(g) V(g)` (19), which is Mathlib's
  `Representation.asAlgebraHom`. Irreducibility is Mathlib's `Representation.IsIrreducible`
  (non-zero, no proper non-zero invariant subspace, p. xxii); equivalence of representations is
  `Representation.Equiv`.
* An irreducible representation `ρ` is *associated with* an element `p ∈ A(G)` when `ρ(p) ≠ 0`;
  for a minimal (central) projection exactly one equivalence class of irreducible
  representations has this property (Theorem 1.3), which is how the thesis attaches the label
  `α` to `p_α`.
-/

namespace BipartiteQS.SchurWeyl

open scoped Kronecker

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

/-- A **projection** in the group algebra (Definition 1.1, p. 4): `p ∈ A(G)` with `p² = p`. -/
def IsProjection (p : MonoidAlgebra ℂ G) : Prop := p * p = p

/-- A **minimal projection** (Definition 1.1, p. 4): a projection `p ≠ 0` that cannot be written
as `p = q + r` with projections `q ≠ 0` and `r ≠ 0`. -/
def IsMinimalProjection (p : MonoidAlgebra ℂ G) : Prop :=
  IsProjection p ∧ p ≠ 0 ∧
    ¬ ∃ q r : MonoidAlgebra ℂ G, IsProjection q ∧ IsProjection r ∧ q ≠ 0 ∧ r ≠ 0 ∧ p = q + r

/-- **Equivalent projections** (Definition 1.1, p. 4): there are invertible `u, v ∈ A(G)` with
`u p v = q`. -/
def ProjEquivalent (p q : MonoidAlgebra ℂ G) : Prop :=
  ∃ u v : (MonoidAlgebra ℂ G)ˣ, (u : MonoidAlgebra ℂ G) * p * v = q

/-- A **central projection** (Definition 1.2, p. 4): an element of the centre `Z(G)` of `A(G)`
with `p² = p`. -/
def IsCentralProjection (p : MonoidAlgebra ℂ G) : Prop :=
  (∀ a : MonoidAlgebra ℂ G, a * p = p * a) ∧ p * p = p

/-- A **minimal central projection** (Definition 1.2, p. 4): a central projection `p ≠ 0` that
cannot be written as `p = q + r` with central projections `q ≠ 0`, `r ≠ 0`. -/
def IsMinimalCentralProjection (p : MonoidAlgebra ℂ G) : Prop :=
  IsCentralProjection p ∧ p ≠ 0 ∧
    ¬ ∃ q r : MonoidAlgebra ℂ G,
      IsCentralProjection q ∧ IsCentralProjection r ∧ q ≠ 0 ∧ r ≠ 0 ∧ p = q + r

/-- The **character** `χ(g) = Tr V(g)` of a representation (23), p. xxiv. -/
noncomputable def character {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (g : G) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

/-- The element `(d_α / |G|) χ_α ∈ A(G)` of (1.1), p. 4, where `d_α = dim V` and `χ_α` is the
character of `ρ`, regarded as the function `g ↦ (d_α/|G|) χ_α(g)` on `G`, i.e. the element
`∑_g (d_α/|G|) χ_α(g) g` of the group algebra. -/
noncomputable def charProjection {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) : MonoidAlgebra ℂ G :=
  ∑ g : G, MonoidAlgebra.single g
    ((Module.finrank ℂ V : ℂ) / (Fintype.card G : ℂ) * character ρ g)

/-- `ρ` is **associated with** `p ∈ A(G)`: `ρ(p) = ∑_g p(g) ρ(g) ≠ 0` ((19), p. xxiii). -/
def AssociatedWith {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (p : MonoidAlgebra ℂ G) : Prop :=
  ρ.asAlgebraHom p ≠ 0

/-- The **isotypic component** of type `σ` in `ρ`: the sum of the images of all intertwining
maps from `σ` into `ρ`. For irreducible `σ` (of class `α`) and the decomposition
`V ≅ ⊕_β V_β^{⊕ m_β}` this is the summand `V_α^{⊕ m_α}` (Corollary 1.4, p. 5). -/
def isotypic {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W) : Submodule ℂ V :=
  ⨆ f : Representation.IntertwiningMap σ ρ, LinearMap.range f.toLinearMap

/-- The representation on `ℂⁿ` given by a homomorphism into `n × n` matrices. -/
noncomputable def matRep {H : Type} [Monoid H] {n : Type} [Fintype n] [DecidableEq n]
    (ρ : H →* Matrix n n ℂ) : Representation ℂ H (n → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix n n ℂ ≃ₐ[ℂ] Module.End ℂ (n → ℂ)).toRingEquiv.toMonoidHom.comp ρ

end BipartiteQS.SchurWeyl


