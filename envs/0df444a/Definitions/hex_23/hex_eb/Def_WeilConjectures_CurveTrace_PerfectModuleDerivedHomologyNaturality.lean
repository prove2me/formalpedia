-- Prove2me | Definitions.hex_23.hex_eb.Def_WeilConjectures_CurveTrace_PerfectModuleDerivedHomologyNaturality
-- name    : WeilConjectures_CurveTrace_PerfectModuleDerivedHomologyNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:38.214982+00:00
-- url     : https://prove2.me/theorems/23eb1373-d0bb-5ee2-8e2e-89e289baf382
-- title:
--   Homology of a module model of a derived object
-- statement:
--   Given a complex $P$ of $R$-modules whose underlying complex of abelian groups represents an object $A$ of the derived category of abelian groups, the homology of $P$ in degree $q$ is identified with $H^q(A)$ (`moduleModelNativeHomologyIso`), naturally.
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Homology of a module model of a derived object -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace WeilConjectures.CurveTrace
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb
variable {R : Type} [Ring R]
  {A : DerivedCategory Ab.{1}} (P : CochainComplex (ModuleCat.{1} R) ℤ)
  (i : A ≅ DerivedCategory.Q.obj
    (((forget₂ (ModuleCat.{1} R) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).obj P))

def moduleModelNativeHomologyIso (q : ℤ) :
    (forget₂ (ModuleCat.{1} R) Ab.{1}).obj (P.homology q) ≅
      (DerivedCategory.homologyFunctor Ab.{1} q).obj A :=
  ((P.sc q).mapHomologyIso (forget₂ (ModuleCat.{1} R) Ab.{1})).symm ≪≫
    ((DerivedCategory.homologyFunctor Ab.{1} q).mapIso i ≪≫
      (DerivedCategory.homologyFunctorFactors Ab.{1} q).app _).symm

variable (d : End A) (φ : End P)
  (hs : d ≫ i.hom = i.hom ≫ DerivedCategory.Q.map
    (((forget₂ (ModuleCat.{1} R) Ab.{1}).mapHomologicalComplex (ComplexShape.up ℤ)).map φ))

end WeilConjectures.CurveTrace


