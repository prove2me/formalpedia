-- Prove2me | Definitions.hex_a7.hex_9a.Def_WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSiteProjection
-- name    : WeilConjectures_TraceFormula_GlueFibrationRfFinishBaseSiteProjection
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:50.99544+00:00
-- url     : https://prove2.me/theorems/a79ab351-123d-5246-8d2a-f6e6899f9857
-- title:
--   Projections of the base change comparison of étale sites
-- statement:
--   The comparison of small étale sites attached to a cartesian square is compatible with the two projections of the fibre product (`finishBase_siteIso_fst`, `finishBase_siteIso_snd`).
-- source:
--   SGA 4, Exp. XVII, 5.1.2; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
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
import Definitions.hex_c0.hex_1c.Def_WeilConjectures_CurveTrace_TraceQuarryPastingShriekSite
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Projections of the base change comparison of étale sites -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting
namespace WeilConjectures.TraceFormula.Glue
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y U P : Scheme.{u}} (i : U ⟶ X) [Etale i] (f : Y ⟶ X)
  (p : P ⟶ U) (g : P ⟶ Y) [Etale g] (H : IsPullback p g i f) (V : U.Etale)

theorem finishBase_siteIso_fst :
    ((shriekCartesianSiteIso i f p g H).hom.app V).left ≫
      pullback.fst (V.hom ≫ i) f = pullback.fst V.hom p := by
  exact ((IsPullback.of_hasPullback V.hom p).paste_vert H).isoPullback_hom_fst

theorem finishBase_siteIso_snd :
    ((shriekCartesianSiteIso i f p g H).hom.app V).left ≫
      pullback.snd (V.hom ≫ i) f = pullback.snd V.hom p ≫ g := by
  exact ((IsPullback.of_hasPullback V.hom p).paste_vert H).isoPullback_hom_snd
end WeilConjectures.TraceFormula.Glue


