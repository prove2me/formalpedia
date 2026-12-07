-- Prove2me | Definitions.hex_ca.hex_6f.Def_WeilConjectures_CurveTrace_TraceConjugateHeavy
-- name    : WeilConjectures_CurveTrace_TraceConjugateHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:09.178593+00:00
-- url     : https://prove2.me/theorems/ca6f3638-8db9-5792-8b94-94b3571f70c9
-- title:
--   Conjugate of the comparison of left adjoints
-- statement:
--   For adjunctions $F\dashv G$ and $F'\dashv G'$ and an isomorphism $e:G'\simeq G$, the conjugate of the induced isomorphism of left adjoints $F\simeq F'$ is $e$ (`conj_leftAdjointUniq_ofNatIsoRight`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_CurveTrace_TraceConjugate`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Mac Lane, Categories for the Working Mathematician, IV.7. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Adjunction.CompositionIso
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Theorems.hex_c5.hex_b9.Thm_WeilConjectures_TraceFormula_Glue_conj_eq_of_unit
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Conjugate of the comparison of left adjoints -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Glue

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Conj

variable {C D : Type*} [Category C] [Category D]

theorem conj_leftAdjointUniq_ofNatIsoRight {F F' : C ⥤ D} {G G' : D ⥤ C} (adj1 : F ⊣ G)
    (adj2 : F' ⊣ G') (e : G' ≅ G) :
    conjugateEquiv adj2 adj1 (adj1.leftAdjointUniq (adj2.ofNatIsoRight e)).hom = e.hom := by
  apply conj_eq_of_unit
  intro c
  rw [Adjunction.unit_leftAdjointUniq_hom_app, unit_ofNatIsoRight_app]

end Conj

local notation "𝒜" => smallEtalePullbackPushforwardAdjunction

end WeilConjectures.TraceFormula.Glue


