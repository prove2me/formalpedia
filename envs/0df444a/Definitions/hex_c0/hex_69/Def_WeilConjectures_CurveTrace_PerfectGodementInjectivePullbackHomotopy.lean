-- Prove2me | Definitions.hex_c0.hex_69.Def_WeilConjectures_CurveTrace_PerfectGodementInjectivePullbackHomotopy
-- name    : WeilConjectures_CurveTrace_PerfectGodementInjectivePullbackHomotopy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:39:25.555545+00:00
-- url     : https://prove2.me/theorems/c069d193-9531-5ecd-8422-86ed3b30dde8
-- title:
--   Comparison with injective resolutions and pullback along an isomorphism
-- statement:
--   For an isomorphism of schemes $f:X\to Y$ and $A$ on $Y_{ét}$, `injectiveComparison_pullback_homotopy`: the two ways from $f^{*}$ of the Godement resolution of $A$ to the injective resolution of $f^{*}A$ agree up to homotopy.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_3a.Def_WeilConjectures_CurveTrace_PerfectGodementInjectivePullbackMap
import Definitions.hex_cc.hex_26.Def_WeilConjectures_CurveTrace_ResolutionMapsHomotopy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Comparison with injective resolutions and pullback along an isomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y)

/-- The homotopy comparing the two maps to the injective resolution of a pullback. -/
def injectiveComparison_pullback_homotopy :
    Homotopy ((pulledNormalizedComparisonPlus f A).hom ≫
      Normalized.injectiveComparison X ((smallEtalePullback f).obj A))
      (injectivePullbackOnPulledResolution f A) := by
  apply resolutionMaps_homotopy (pulledNormalizedAugmentationPlus f A).hom
  rw [injectivePullbackOnPulledResolution_augmentation]
  have hp := congrArg (fun z : DerivedResolution.singlePlus ((smallEtalePullback f).obj A) ⟶
      Normalized.plus X ((smallEtalePullback f).obj A) => z.hom)
    (pulledNormalizedAugmentation_compare f A)
  simp only [ObjectProperty.FullSubcategory.comp_hom] at hp
  rw [← Category.assoc, hp]
  exact resolutionToInjective_augmentation _ _ _

end WeilConjectures.CurveTrace.Godement


