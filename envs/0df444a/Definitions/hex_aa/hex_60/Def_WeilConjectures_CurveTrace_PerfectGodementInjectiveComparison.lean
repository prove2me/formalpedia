-- Prove2me | Definitions.hex_aa.hex_60.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveComparison
-- name    : WeilConjectures_CurveTrace_PerfectGodementInjectiveComparison
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:41:43.685759+00:00
-- url     : https://prove2.me/theorems/aa601aa9-61e7-5732-994a-d63a2f6e0ee1
-- title:
--   From the Godement resolution to an injective resolution
-- statement:
--   `injectiveComparison X A`: the map from the normalized Godement resolution of $A$ (extended to $\mathbb Z$) to the chosen injective resolution, over the identity of $A$; `injectiveComparisonPlus`: the same in bounded-below complexes, compatible with augmentations.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_53.hex_17.Def_WeilConjectures_CurveTrace_InjectiveNativeFactors
import Definitions.hex_8e.hex_d3.Def_WeilConjectures_CurveTrace_InjectiveResolutionComparison
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # From the Godement resolution to an injective resolution -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0}) (A : SmallEtaleAbelianSheaf X)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The map from the Godement resolution to the chosen injective resolution. -/
def injectiveComparison : extended X A ⟶ (CompactSupportModel.resolution A).cochainComplex :=
  resolutionToInjective (extended X A) (augmentationPlus X A).hom (CompactSupportModel.resolution A)

/-- The same map as a map of bounded-below complexes. -/
def injectiveComparisonPlus : plus X A ⟶ DerivedResolution.injectivePlus (CompactSupportModel.resolution A) :=
  ObjectProperty.homMk (injectiveComparison X A)

theorem injectiveComparison_augmentation :
    augmentationPlus X A ≫ injectiveComparisonPlus X A =
      DerivedResolution.injectiveAugmentationPlus (CompactSupportModel.resolution A) := by
  apply ObjectProperty.hom_ext
  exact resolutionToInjective_augmentation (extended X A) (augmentationPlus X A).hom _

end WeilConjectures.CurveTrace.Godement.Normalized


