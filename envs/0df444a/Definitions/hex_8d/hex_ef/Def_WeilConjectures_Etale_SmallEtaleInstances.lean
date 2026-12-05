-- Prove2me | Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
-- name    : WeilConjectures_Etale_SmallEtaleInstances
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:37:01.060932+00:00
-- url     : https://prove2.me/theorems/8defdd48-9dab-4ad1-83cf-8d413092f3ff
-- title:
--   Named instances on the small étale site: sheafification and Ext-groups of abelian sheaves
-- statement:
--   Let $Y$ be a scheme. This file records, under fixed names, two facts about the small étale site of $Y$ which Lean otherwise finds by instance search:
--
--   * presheaves of abelian groups on the small étale site of $Y$ admit sheafification;
--   * the abelian category of abelian sheaves on the small étale site of $Y$ has $\operatorname{Ext}$-groups, so that étale cohomology $H^i(Y_{\mathrm{et}},F)=\operatorname{Ext}^i(\mathbb Z,F)$ is defined.
--
--   **Formalization Note.** Both are instances with no mathematical content beyond Mathlib. Giving them names fixes one instance term for all files that use étale cohomology, so that statements written in different files refer to the same objects.
-- source:
--   Mathlib: the small étale site `AlgebraicGeometry.Scheme.smallEtaleTopology` and sheaf cohomology as Ext-groups, `CategoryTheory.Sheaf.H`. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Named instances on the small étale site: sheafification and Ext-groups of abelian sheaves -/

open CategoryTheory AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

/-- Presheaves of abelian groups on the small étale site of `Y` admit sheafification. -/
instance smallEtaleSite_hasSheafify (Y : Scheme.{u}) :
    HasSheafify (smallEtaleSiteTopology Y) Ab.{u + 1} := inferInstance

/-- The category of abelian sheaves on the small étale site of `Y` has `Ext`-groups. -/
instance smallEtaleAbelianSheaf_hasExt (Y : Scheme.{u}) :
    HasExt.{u + 1} (SmallEtaleAbelianSheaf Y) := inferInstance

end WeilConjectures.Etale


