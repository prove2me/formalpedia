-- Prove2me | Definitions.hex_de.hex_ba.Def_WeilConjectures_Etale_DerivedInstances
-- name    : WeilConjectures_Etale_DerivedInstances
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:31.327912+00:00
-- url     : https://prove2.me/theorems/deba60ce-1dad-40df-9de0-d0cc61afa8d2
-- title:
--   Derived categories of abelian groups, modules and étale sheaves
-- statement:
--   Mathlib's derived category of an abelian category is a choice, recorded by the class `HasDerivedCategory`. This bundle fixes that choice, once for the whole project, in three cases: abelian groups, modules over a ring, and abelian sheaves on the small étale site of a scheme. In each case it is Mathlib's standard construction (localization of the homotopy category of cochain complexes at quasi-isomorphisms).
--
--   The three declarations are definitions, not global instances: a file that needs one of them activates it locally. Using the same named choice everywhere avoids having two derived categories of the same abelian category that are not definitionally equal.
-- source:
--   Mathlib, `HasDerivedCategory.standard` (`Mathlib/Algebra/Homology/DerivedCategory/Basic.lean`). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived categories of abelian groups, modules and étale sheaves -/

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u v w

/-- The standard derived category of the category of abelian groups; a definition to be activated as a local instance. -/
@[instance_reducible] noncomputable def hasDerivedCategoryAb : HasDerivedCategory Ab.{u} :=
  HasDerivedCategory.standard _

/-- The standard derived category of the category of modules over a ring; a definition to be activated as a local instance. -/
@[instance_reducible] noncomputable def hasDerivedCategoryModuleCat (R : Type w) [Ring R] :
    HasDerivedCategory (ModuleCat.{v} R) :=
  HasDerivedCategory.standard _

/-- The standard derived category of abelian sheaves on the small étale site of a scheme; a definition to be activated as a local instance. -/
@[instance_reducible] noncomputable def hasDerivedCategorySmallEtale (X : Scheme.{u}) :
    HasDerivedCategory (SmallEtaleAbelianSheaf X) :=
  HasDerivedCategory.standard _

end WeilConjectures.Etale


