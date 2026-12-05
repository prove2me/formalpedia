-- Prove2me | Definitions.hex_5f.hex_cd.Def_FiniteFields_Etale_CohomologyComplement
-- name    : FiniteFields_Etale_CohomologyComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:51:44.640744+00:00
-- url     : https://prove2.me/theorems/5fcd8c49-7667-5c28-9eb8-4c50f3665c24
-- title:
--   Functoriality of étale cohomology in the coefficient sheaf
-- statement:
--   For a scheme $X$, a morphism $f:F\to G$ of abelian sheaves on the small étale site of $X$ and $n\in\mathbb N$, `smallEtaleCohomology_map f n` is the induced group homomorphism $H^n(X_{\mathrm{et}},F)\to H^n(X_{\mathrm{et}},G)$ (postcomposition on Ext groups).
--
--   **Formalization Note.** A complement to the published file `FiniteFields_Etale_Cohomology`, holding this single definition.
-- source:
--   Auxiliary material of this formalization (étale cohomology), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Functoriality of étale cohomology in the coefficient sheaf -/

noncomputable section

open CategoryTheory

namespace FiniteFields.Etale

open AlgebraicGeometry CategoryTheory.Abelian CategoryTheory.Limits

universe u

/-- The map `H^n(X_et, F) → H^n(X_et, G)` induced by a morphism of abelian sheaves `F ⟶ G`. -/
noncomputable def smallEtaleCohomology_map {X : Scheme.{u}}
    {F G : SmallEtaleAbelianSheaf X} (f : F ⟶ G) (n : ℕ) :
    SmallEtaleCohomology X F n →+ SmallEtaleCohomology X G n :=
  Sheaf.H.map f n

end FiniteFields.Etale


