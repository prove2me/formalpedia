-- Prove2me | Definitions.hex_f9.hex_bf.Def_WeilConjectures_Etale_PullbackComp
-- name    : WeilConjectures_Etale_PullbackComp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:17:06.046336+00:00
-- url     : https://prove2.me/theorems/f9bf52ff-a498-4751-96f5-101509898188
-- title:
--   Functoriality of pullback on étale cohomology with constant coefficients
-- statement:
--   Let $h\colon Z\to Y$ and $g\colon Y\to X$ be morphisms of schemes and $A$ an abelian group. Write $g^*\colon H^i(X,\underline A)\to H^i(Y,\underline A)$ for the pullback on étale cohomology of constant sheaves.
--
--   - The identifications $g^*\underline A_X\cong\underline A_Y$ are compatible with composition: the one for $g\circ h$ is the composite of $h^*$ of the one for $g$ with the one for $h$, through $(g\circ h)^*\cong h^*g^*$.
--   - $(g\circ h)^*=h^*\circ g^*$ and $\mathrm{id}^*=\mathrm{id}$ on $H^i(-,\underline A)$, for every $i$.
-- source:
--   No published statement was used; functoriality of pullback is implicit in Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 36.1 (tag 03Q0), p. 48. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Functoriality of pullback on étale cohomology with constant coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y Z : Scheme.{u}} (g : Y ⟶ X) (h : Z ⟶ Y)

lemma constIso_comp_hom (A : Ab.{u + 1}) :
    ((smallEtalePullbackComp h g).inv.app (const X A)) ≫ (constIso (h ≫ g) A).hom =
      (smallEtalePullback h).map (constIso g A).hom ≫ (constIso h A).hom := by
  have := congrArg (fun e ↦ e.hom.app A) (smallEtalePullbackConstantIso_comp h g)
  simpa [constIso] using this

lemma constIso_comp_inv (A : Ab.{u + 1}) :
    (constIso (h ≫ g) A).inv ≫ (smallEtalePullbackComp h g).hom.app (const X A) =
      (constIso h A).inv ≫ (smallEtalePullback h).map (constIso g A).inv := by
  have h1 := constIso_comp_hom g h A
  have := congrArg Iso.inv (Iso.ext (α := ((smallEtalePullbackComp h g).app (const X A)).symm ≪≫
    constIso (h ≫ g) A) (β := (smallEtalePullback h).mapIso (constIso g A) ≪≫ constIso h A) h1)
  simpa using this

theorem pullbackH_comp (A : Ab.{u + 1}) (i : ℕ) (e : SmallEtaleCohomology X (const X A) i) :
    pullbackH (h ≫ g) A i e = pullbackH h A i (pullbackH g A i e) := by
  simp only [pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [← mapExactFunctor_natIso (smallEtalePullback g ⋙ smallEtalePullback h)
    (smallEtalePullback (h ≫ g)) (smallEtalePullbackComp h g).symm e,
    mapExactFunctor_functor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]
  simp only [Iso.symm_inv, Iso.symm_hom, Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀]
  rw [constIso_comp_hom g h A, constIso_comp_inv g h (AddCommGrpCat.of (ULift.{u + 1, 0} ℤ))]

theorem pullbackH_id (A : Ab.{u + 1}) (i : ℕ) (e : SmallEtaleCohomology X (const X A) i) :
    pullbackH (𝟙 X) A i e = e := by
  have h1 : ∀ B : Ab.{u + 1}, constIso (𝟙 X) B = (smallEtalePullbackId X).app (const X B) :=
    fun B ↦ by
      ext1
      rw [constIso, smallEtalePullbackConstantIso_id]
      simp
  simp only [pullbackH, AddMonoidHom.coe_mk, ZeroHom.coe_mk, h1]
  exact mapExactFunctor_conj _ (smallEtalePullbackId X) e

end WeilConjectures.Etale


