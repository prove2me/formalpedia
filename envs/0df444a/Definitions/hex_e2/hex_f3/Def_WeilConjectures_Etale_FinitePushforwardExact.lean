-- Prove2me | Definitions.hex_e2.hex_f3.Def_WeilConjectures_Etale_FinitePushforwardExact
-- name    : WeilConjectures_Etale_FinitePushforwardExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:09.713323+00:00
-- url     : https://prove2.me/theorems/e2f3a011-578a-505a-b864-d566e9175810
-- title:
--   Pushforward of étale sheaves along a finite morphism: adjunction and additivity
-- statement:
--   For a finite morphism of schemes $f:Y\to X$, the pushforward $f_*$ on abelian sheaves of the small étale sites is a right adjoint and additive (`pushforward_isRightAdjoint_finite`, `pushforward_additive_finite`).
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

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward of étale sheaves along a finite morphism: adjunction and additivity -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]

instance pushforward_isRightAdjoint_finite : (smallEtalePushforward f).IsRightAdjoint :=
  (smallEtalePullbackPushforwardAdjunction f).isRightAdjoint

instance pushforward_additive_finite : (smallEtalePushforward f).Additive :=
  leftExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [leftExactFunctor_iff]
    infer_instance)

end WeilConjectures.Etale


