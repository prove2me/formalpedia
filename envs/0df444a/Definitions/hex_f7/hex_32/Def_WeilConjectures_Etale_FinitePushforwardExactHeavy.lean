-- Prove2me | Definitions.hex_f7.hex_32.Def_WeilConjectures_Etale_FinitePushforwardExactHeavy
-- name    : WeilConjectures_Etale_FinitePushforwardExactHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:40:12.358842+00:00
-- url     : https://prove2.me/theorems/f7321e3d-86b7-5a3c-a281-aaec70a05d1f
-- title:
--   Pushforward along a finite morphism is exact
-- statement:
--   For a finite morphism $f:Y\to X$, $f_*$ preserves epimorphisms of abelian étale sheaves; hence it preserves homology and finite colimits: $f_*$ is exact.
--
--   **Formalization Note.** Companion file of `WeilConjectures_Etale_FinitePushforwardExact`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   SGA 4, Exp. VIII, 5.5; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_10.hex_11.Def_WeilConjectures_Etale_ClosedLift
import Definitions.hex_02.hex_e9.Def_WeilConjectures_Etale_EtaleSectionTransport
import Definitions.hex_07.hex_b1.Def_WeilConjectures_Etale_FiniteEtaleRankOne
import Definitions.hex_92.hex_26.Def_WeilConjectures_Etale_FinitePushforward
import Definitions.hex_aa.hex_10.Def_WeilConjectures_Etale_FiniteSplitResidueFields
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints
import Definitions.hex_fc.hex_44.Def_WeilConjectures_Etale_OpenImmersion
import Definitions.hex_17.hex_09.Def_WeilConjectures_Etale_PointUlift
import Definitions.hex_b7.hex_b6.Def_WeilConjectures_Etale_RationalPointBaseChange
import Definitions.hex_7f.hex_b3.Def_WeilConjectures_Etale_ResidueFieldFractions
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_26.hex_ed.Def_WeilConjectures_Etale_StalkPullback
import Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift
import Theorems.hex_f6.hex_62.Thm_WeilConjectures_Etale_pushforward_isLocallySurjective
import Definitions.hex_e2.hex_f3.Def_WeilConjectures_Etale_FinitePushforwardExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward along a finite morphism is exact -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]

instance pushforward_preservesEpimorphisms_finite :
    (smallEtalePushforward f).PreservesEpimorphisms := by
  constructor
  intro G G'' φ hφ
  rw [← Sheaf.isLocallySurjective_iff_epi'] at hφ ⊢
  exact pushforward_isLocallySurjective f φ

instance pushforward_preservesHomology_finite : (smallEtalePushforward f).PreservesHomology := by
  have : PreservesFiniteLimits (smallEtalePushforward f) := inferInstance
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

instance pushforward_preservesFiniteColimits_finite :
    PreservesFiniteColimits (smallEtalePushforward f) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end WeilConjectures.Etale


