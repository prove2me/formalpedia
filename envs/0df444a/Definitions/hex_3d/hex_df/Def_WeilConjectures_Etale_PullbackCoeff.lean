-- Prove2me | Definitions.hex_3d.hex_df.Def_WeilConjectures_Etale_PullbackCoeff
-- name    : WeilConjectures_Etale_PullbackCoeff
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:40:58.191279+00:00
-- url     : https://prove2.me/theorems/3ddff4c6-cc27-417c-95ec-eee1db7ac053
-- title:
--   Pullback on étale cohomology with arbitrary coefficients
-- statement:
--   Let $g\colon Y'\to Y$ be a morphism of schemes, $F$ an abelian étale sheaf on $Y$, $G$ one on $Y'$, and $\beta\colon F\to g_*G$ a morphism. Let $\beta^\flat\colon g^*F\to G$ be its adjoint.
--
--   - The **pullback along $\beta$** is the additive map $H^i(Y,F)\to H^i(Y',G)$, $e\mapsto c^{-1}\circ g^*(e)\circ\beta^\flat$, where $c\colon g^*\underline{\mathbb Z}\cong\underline{\mathbb Z}$ and $H^i=\operatorname{Ext}^i(\underline{\mathbb Z},-)$.
--   - For a constant sheaf, $\beta_A\colon\underline A_Y\to g_*\underline A_{Y'}$ is the adjoint of $g^*\underline A_Y\cong\underline A_{Y'}$.
--   - $\beta\mapsto\beta^\flat$ is natural: a commutative square between $\beta_1$ and $\beta_2$ gives a commutative square between $\beta_1^\flat$ and $\beta_2^\flat$.
--   - Three morphisms $\beta_1,\beta_2,\beta_3$ compatible with two short complexes give a morphism of short complexes $g^*S\to S'$.
--
--   The comparison with the pullback for constant coefficients and the compatibility with boundary maps are not part of this bundle.
-- source:
--   No published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Abelian.ShortExact
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_33.hex_fa.Def_FiniteFields_Etale_ConstantPullback
import Definitions.hex_d5.hex_e0.Def_FiniteFields_Etale_ConstantPullbackCoherence
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_9d.hex_23.Def_FiniteFields_Etale_FiniteCoefficientsSurjectivity
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_36.hex_86.Def_WeilConjectures_Etale_ExtNatIso
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pullback on étale cohomology with arbitrary coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)

/-- The adjunction between inverse image and direct image of abelian étale sheaves along `g`. -/
abbrev adjG := smallEtalePullbackPushforwardAdjunction g

/-- The morphism `g^* F ⟶ G` adjoint to a morphism `F ⟶ g_* G`. -/
abbrev flat {F : SmallEtaleAbelianSheaf Y} {G : SmallEtaleAbelianSheaf Y'}
    (β : F ⟶ (smallEtalePushforward g).obj G) : (smallEtalePullback g).obj F ⟶ G :=
  ((adjG g).homEquiv F G).symm β

/-- The pullback on cohomology `H^i(Y, F) → H^i(Y', G)` attached to a morphism `F ⟶ g_* G`. -/
def pullbackCoeff {F : SmallEtaleAbelianSheaf Y} {G : SmallEtaleAbelianSheaf Y'}
    (β : F ⟶ (smallEtalePushforward g).obj G) (i : ℕ) : F.H i →+ G.H i where
  toFun e := (Ext.mk₀ (constIso g (AddCommGrpCat.of (ULift ℤ))).inv).comp
    ((Ext.mapExactFunctor (smallEtalePullback g) e).comp (Ext.mk₀ (flat g β)) (add_zero i))
    (zero_add i)
  map_zero' := by simp [Ext.mapExactFunctor_zero]
  map_add' a b := by simp [Ext.mapExactFunctor_add, Ext.add_comp, Ext.comp_add]

/-- The morphism from the constant sheaf on `Y` to the direct image of the constant sheaf on `Y'`, adjoint to the identification of the inverse image of a constant sheaf. -/
abbrev betaConst (A : Ab.{u + 1}) : const Y A ⟶ (smallEtalePushforward g).obj (const Y' A) :=
  (adjG g).homEquiv _ _ (constIso g A).hom

lemma flat_naturality {F₁ F₂ : SmallEtaleAbelianSheaf Y} {G₁ G₂ : SmallEtaleAbelianSheaf Y'}
    (φ : F₁ ⟶ F₂) (ψ : G₁ ⟶ G₂)
    (β₁ : F₁ ⟶ (smallEtalePushforward g).obj G₁) (β₂ : F₂ ⟶ (smallEtalePushforward g).obj G₂)
    (h : φ ≫ β₂ = β₁ ≫ (smallEtalePushforward g).map ψ) :
    (smallEtalePullback g).map φ ≫ flat g β₂ = flat g β₁ ≫ ψ := by
  rw [flat, flat, ← Adjunction.homEquiv_naturality_left_symm, h,
    Adjunction.homEquiv_naturality_right_symm]

variable {S : ShortComplex (SmallEtaleAbelianSheaf Y)} {S' : ShortComplex (SmallEtaleAbelianSheaf Y')}
  (hS : S.ShortExact) (hS' : S'.ShortExact)
  (β₁ : S.X₁ ⟶ (smallEtalePushforward g).obj S'.X₁) (β₂ : S.X₂ ⟶ (smallEtalePushforward g).obj S'.X₂)
  (β₃ : S.X₃ ⟶ (smallEtalePushforward g).obj S'.X₃)
  (h₁₂ : S.f ≫ β₂ = β₁ ≫ (smallEtalePushforward g).map S'.f)
  (h₂₃ : S.g ≫ β₃ = β₂ ≫ (smallEtalePushforward g).map S'.g)

/-- The morphism of short complexes from the inverse image of `S` to `S'` given by three compatible morphisms to direct images. -/
@[simps]
def flatMap : S.map (smallEtalePullback g) ⟶ S' where
  τ₁ := flat g β₁
  τ₂ := flat g β₂
  τ₃ := flat g β₃
  comm₁₂ := (flat_naturality g S.f S'.f β₁ β₂ h₁₂).symm
  comm₂₃ := (flat_naturality g S.g S'.g β₂ β₃ h₂₃).symm

end WeilConjectures.Etale


