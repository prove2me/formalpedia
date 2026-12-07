-- Prove2me | Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
-- name    : BosonAntiConc_RepBasics
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:35:39.646582+00:00
-- url     : https://prove2.me/theorems/4fb96aa9-d81b-5b6a-b29f-6c7648824700
-- title:
--   Invariant, irreducible and equivalent subspaces of a family of operators; isotypic components; commutants
-- statement:
--   General representation-theoretic vocabulary for a family of linear operators $\rho(g)$, $g\in G$, on a complex vector space $V$ (a group representation $\rho:G\to\mathrm{GL}(V)$ is such a family).
--
--   1. A subspace $V'\subseteq V$ is **invariant** if $\rho(g)V'\subseteq V'$ for every $g$.
--   2. $V'$ is an **irreducible invariant subspace** if it is nonzero, invariant, and its only invariant subspaces are $\{0\}$ and $V'$; the whole space is **irreducible** if $V$ itself is.
--   3. Two invariant subspaces $V_1\subseteq V$ (under $\rho$) and $V_2\subseteq V'$ (under $\rho'$) are **equivalent** if there is a linear isomorphism $e:V_1\to V_2$ with $e(\rho(g)x)=\rho'(g)e(x)$ for all $g$ and $x\in V_1$ (an equivariant isomorphism).
--   4. A linear map $T:V\to V'$ is an **intertwiner** if $T\circ\rho(g)=\rho'(g)\circ T$ for all $g$.
--   5. The **isotypic component** of the type of an invariant subspace $V_0$ is the sum of all irreducible invariant subspaces equivalent to $V_0$.
--   6. The **commutant** of a set $S$ of operators is the set of all linear operators commuting with every element of $S$.
--
--   These notions are used for Lemma 1 (Appendix A), for the $U(m)$-action $\omega$ on the operator space and for the joint $U(m)\times\mathfrak{sl}_2$ action of the Howe duality.
--
--   **Formalization Note** Representations are passed as plain families `G → Module.End ℂ V`, so that the same predicates apply to a Mathlib `Representation`, to the adjoint action of $U(m)$ and to the family $\{\omega(U)\}\cup\{L,R\}$. Equivalence of subspaces is stated with a linear equivalence between the subspaces and an equivariance condition that avoids membership proofs.
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, Appendix A, pp. 14–15 (Lemma 1 vocabulary); Appendix B, pp. 20–22 (isotypic components, mutual centralizers)

import Mathlib

/-!
# Invariant and irreducible subspaces of a family of operators

General representation-theoretic vocabulary used by the mission
*Boson sampling beyond the dilute regime: second moments and anti-concentration*
(Mhiri, Thomas, Monbroussou, Chabaud, Holmes, Kashefi, arXiv:2604.14323v1, Appendix A, pp. 14–15).

A representation is given here simply as a family `ρ : G → Module.End ℂ V` of linear operators
indexed by the group elements (a `Representation ℂ G V` is such a family through its coercion).
All notions below only use the family, never the group law, so they apply verbatim to a
`Representation`, to the adjoint action `ω_n` of `U(m)` and to the joint `U(m) × 𝔰𝔩₂` action.
-/

noncomputable section

namespace BosonAntiConc

variable {G : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A subspace `V'` is **invariant** under the family `ρ` if every `ρ g` maps it into itself. -/
def IsInvariant (ρ : G → Module.End ℂ V) (V' : Submodule ℂ V) : Prop :=
  ∀ g, ∀ x ∈ V', ρ g x ∈ V'

/-- A subspace `V'` is an **irreducible invariant subspace** of `ρ`: it is nonzero, invariant,
and its only invariant subspaces are `0` and itself. -/
def IsIrreducibleSub (ρ : G → Module.End ℂ V) (V' : Submodule ℂ V) : Prop :=
  V' ≠ ⊥ ∧ IsInvariant ρ V' ∧
    ∀ V'' : Submodule ℂ V, V'' ≤ V' → IsInvariant ρ V'' → V'' = ⊥ ∨ V'' = V'

/-- The whole space is **irreducible** under `ρ` (it is nonzero and has no invariant subspace
other than `0` and itself). -/
def IsIrreducibleRep (ρ : G → Module.End ℂ V) : Prop :=
  IsIrreducibleSub ρ ⊤

/-- An **equivariant isomorphism** between invariant subspaces `V₁ ⊆ V` (under `ρ`) and
`V₂ ⊆ V'` (under `ρ'`): a linear equivalence `e : V₁ ≃ V₂` with `e (ρ g x) = ρ' g (e x)` for
every `g` and `x ∈ V₁`. -/
def IsEquivariantEquiv {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (ρ : G → Module.End ℂ V) (ρ' : G → Module.End ℂ V')
    {V₁ : Submodule ℂ V} {V₂ : Submodule ℂ V'} (e : V₁ ≃ₗ[ℂ] V₂) : Prop :=
  ∀ g (x y : V₁), (y : V) = ρ g x → ((e y : V₂) : V') = ρ' g (e x)

/-- Two invariant subspaces are **equivalent** (isomorphic as representations) if there is an
equivariant linear isomorphism between them. -/
def SubEquivalent {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (ρ : G → Module.End ℂ V) (ρ' : G → Module.End ℂ V')
    (V₁ : Submodule ℂ V) (V₂ : Submodule ℂ V') : Prop :=
  ∃ e : V₁ ≃ₗ[ℂ] V₂, IsEquivariantEquiv ρ ρ' e

/-- A linear map `T : V → V'` is an **intertwiner** from `ρ` to `ρ'`: `T ∘ ρ g = ρ' g ∘ T`. -/
def IsIntertwiner {V' : Type*} [AddCommGroup V'] [Module ℂ V']
    (ρ : G → Module.End ℂ V) (ρ' : G → Module.End ℂ V') (T : V →ₗ[ℂ] V') : Prop :=
  ∀ g, T ∘ₗ ρ g = ρ' g ∘ₗ T

/-- The **isotypic component** of `ρ` of the type of the invariant subspace `V₀`: the sum of all
irreducible invariant subspaces equivalent to `V₀`. -/
def isotypic (ρ : G → Module.End ℂ V) (V₀ : Submodule ℂ V) : Submodule ℂ V :=
  sSup {V₁ | IsIrreducibleSub ρ V₁ ∧ SubEquivalent ρ ρ V₁ V₀}

/-- The **commutant** of a set `S` of operators on `V`: all linear operators commuting with
every element of `S` (Mathlib's `Set.centralizer` in the ring `Module.End ℂ V`). -/
abbrev commutant (S : Set (Module.End ℂ V)) : Set (Module.End ℂ V) :=
  Set.centralizer S

end BosonAntiConc


