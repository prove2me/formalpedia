-- Prove2me | Definitions.hex_29.hex_04.Def_DaviesMFHeis_Rep
-- name    : DaviesMFHeis_Rep
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:11:56.288191+00:00
-- url     : https://prove2.me/theorems/29049f9c-88af-5ff6-88e7-ab4f5fd5bf71
-- title:
--   Unitary representations, invariant and irreducible subspaces, equivalent subrepresentations
-- statement:
--   For a representation $R:G\to\mathrm{End}(V)$ of a group $G$ on a complex inner-product space $V$ (unitary when $\langle R(g)v,R(g)w\rangle=\langle v,w\rangle$, the published `RepGQML.IsUnitaryRep`), a subspace $W$ is **invariant** if $R(g)W\subseteq W$ for all $g$; it is an **irreducible** invariant subspace if moreover $W\ne0$ and its only invariant subspaces are $0$ and $W$. Two invariant subspaces $W_1,W_2$ carry **equivalent** subrepresentations if some linear map maps $W_1$ bijectively onto $W_2$ and commutes with the action on $W_1$ (p. 26).
-- source:
--   arXiv:2607.21798v1, Appendix A.1, p. 26

import Mathlib
import Definitions.hex_3d.hex_3f.Def_RepGQML_IsUnitaryRep

/-!
# Unitary representations, invariant and irreducible subspaces, equivalence

Basso, Bergamaschi, Lin, Ragone, Stubbs, arXiv:2607.21798v1, Appendix A.1, p. 26.

**Formalization Note.** A representation of a group `G` on a complex inner product space `V` is a
Mathlib `Representation ℂ G V` (a monoid homomorphism `G →* (V →ₗ[ℂ] V)`); unitarity is the published
`RepGQML.IsUnitaryRep` (every `R g` preserves the inner product). Two invariant subspaces are equivalent subrepresentations when an
invertible intertwiner maps one onto the other; it is encoded as a linear map of `V` that is a
bijection between them and commutes with the action on the first.
-/

namespace DaviesMFHeis

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- `W` is an invariant subspace: `R(g) w ∈ W` for all `w ∈ W`, `g ∈ G`. -/
def IsInvariant (R : Representation ℂ G V) (W : Submodule ℂ V) : Prop :=
  ∀ g, ∀ w ∈ W, R g w ∈ W

/-- `W` is an irreducible invariant subspace (an irrep inside `V`): nonzero, invariant, and with no
invariant subspaces other than `0` and `W`. -/
def IsIrreducibleSub (R : Representation ℂ G V) (W : Submodule ℂ V) : Prop :=
  IsInvariant R W ∧ W ≠ ⊥ ∧ ∀ W' ≤ W, IsInvariant R W' → W' = ⊥ ∨ W' = W

/-- The subrepresentations on the invariant subspaces `W₁`, `W₂` are equivalent: some linear `T`
maps `W₁` bijectively onto `W₂` with `T R(g) = R(g) T` on `W₁`. -/
def SubEquivalent (R : Representation ℂ G V) (W₁ W₂ : Submodule ℂ V) : Prop :=
  ∃ T : V →ₗ[ℂ] V, Set.BijOn T W₁ W₂ ∧ ∀ g, ∀ x ∈ W₁, T (R g x) = R g (T x)

end DaviesMFHeis


