-- Prove2me | Definitions.hex_04.hex_89.Def_AlgebraicGeometry_Scheme_BoundaryUnits_BoundaryUnitsFiniteGeneration
-- name    : AlgebraicGeometry_Scheme_BoundaryUnits_BoundaryUnitsFiniteGeneration
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:06.342761+00:00
-- url     : https://prove2.me/theorems/0489de03-2eb0-59c1-b4bf-e0b75726a45a
-- title:
--   Units on an open subscheme and their orders along boundary divisors
-- statement:
--   Let $X$ be a scheme and $U\subseteq X$ an open subscheme.
--
--   - `BoundaryIndex X U`: the generic points $z$ of the complement $X\setminus U$ whose local ring $\mathcal O_{X,z}$ has Krull dimension $1$ (the codimension-one components of the boundary).
--   - `constantsRingHom k X c U`: for a morphism $c:X\to\operatorname{Spec}k$ to the spectrum of a field, the ring map $k\to\Gamma(U,\mathcal O_X)$; `constantUnits k X c U` is the image of $k^\times$ in $\Gamma(U,\mathcal O_X)^\times$.
--   - `orderMap X U`: for $X$ noetherian and integral and $U$ nonempty, the group homomorphism $\Gamma(U,\mathcal O_X)^\times\to\mathbb Z^{\texttt{BoundaryIndex}\,X\,U}$, $f\mapsto(\operatorname{ord}_z f)_z$, sending a unit to its orders along the boundary components, read in the function field.
-- source:
--   Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 28.2 (tag 04L5): for $X$ integral and locally of finite type over an algebraically closed field $k$, $\mathcal O^*(X)/k^*$ is finitely generated, p. 52. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Units on an open subscheme and their orders along boundary divisors -/

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace Order Opposite

namespace AlgebraicGeometry.Scheme.BoundaryUnits

/-- The generic points of the complement of `U` whose local ring has dimension one. -/
def BoundaryIndex (X : Scheme.{u}) (U : X.Opens) :=
  {z : ↥((U : Set X)ᶜ) // z ∈ genericPoints ↥((U : Set X)ᶜ) ∧
    ringKrullDim (X.presheaf.stalk z.1) = 1}

/-- The ring map from the base field `k` to the sections over `U`, induced by the structure morphism. -/
def constantsRingHom (k : Type u) [hk : Field k] (X : Scheme.{u})
    (c : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : k →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ c.appTop ≫
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

/-- The subgroup of units over `U` coming from units of the base field. -/
def constantUnits (k : Type u) [hk : Field k] (X : Scheme.{u})
    (c : X ⟶ Spec (CommRingCat.of k)) (U : X.Opens) : Subgroup Γ(X, U)ˣ :=
  (Units.map (constantsRingHom k X c U).toMonoidHom).range

/-- The homomorphism sending a unit over `U` to its orders along the codimension-one boundary components. -/
def orderMap (X : Scheme.{u}) [hn : IsNoetherian X] [hi : IsIntegral X]
    (U : X.Opens) [hu : Nonempty U] :
    Γ(X, U)ˣ →* Multiplicative (BoundaryIndex X U → ℤ) where
  toFun f := Multiplicative.ofAdd (fun z =>
    X.ord (X.germToFunctionField U (f : Γ(X, U))) z.1.1)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext z
    change X.ord (X.germToFunctionField U (1 : Γ(X, U))) z.1.1 = 0
    have heq := X.ord_mul (x := z.1.1) (f := (1 : X.functionField))
      (g := (1 : X.functionField)) one_ne_zero one_ne_zero
    simp only [map_one, one_mul] at heq ⊢
    omega
  map_mul' f g := by
    apply Multiplicative.toAdd.injective
    funext z
    change X.ord (X.germToFunctionField U ((f : Γ(X, U)) * (g : Γ(X, U)))) z.1.1 = _
    rw [map_mul]
    have hf : X.germToFunctionField U (f : Γ(X, U)) ≠ 0 :=
      ((Units.isUnit f).map (X.germToFunctionField U).hom).ne_zero
    have hg : X.germToFunctionField U (g : Γ(X, U)) ≠ 0 :=
      ((Units.isUnit g).map (X.germToFunctionField U).hom).ne_zero
    exact X.ord_mul hf hg

end AlgebraicGeometry.Scheme.BoundaryUnits


