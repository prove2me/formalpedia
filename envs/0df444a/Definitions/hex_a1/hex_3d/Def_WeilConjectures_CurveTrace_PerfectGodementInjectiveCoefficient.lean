-- Prove2me | Definitions.hex_a1.hex_3d.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveCoefficient
-- name    : WeilConjectures_CurveTrace_PerfectGodementInjectiveCoefficient
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:28.433407+00:00
-- url     : https://prove2.me/theorems/a13d9689-71b9-5d4d-8fe5-8db0d4472db2
-- title:
--   Comparison with injective resolutions is natural in the sheaf, up to homotopy
-- statement:
--   For $a:A\to B$, `injectiveComparison_coefficient_homotopy`: the comparison maps from the normalized Godement resolution to the chosen injective resolutions commute with $a$ up to a chosen homotopy.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d9.hex_b8.Def_WeilConjectures_CurveTrace_InjectiveCoefficientMaps
import Definitions.hex_aa.hex_60.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveComparison
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
import Definitions.hex_cc.hex_26.Def_WeilConjectures_CurveTrace_ResolutionMapsHomotopy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Comparison with injective resolutions is natural in the sheaf, up to homotopy -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

variable (X : Scheme.{0}) {A B : SmallEtaleAbelianSheaf X} (a : A ⟶ B)

/-- The homotopy making the comparison with injective resolutions natural. -/
def injectiveComparison_coefficient_homotopy :
    Homotopy ((plusCoefficientMap X a).hom ≫ injectiveComparison X B)
      (injectiveComparison X A ≫
        injectiveCoefficientMap (CompactSupportModel.resolution A) (CompactSupportModel.resolution B) a) := by
  apply resolutionMaps_homotopy (augmentationPlus X A).hom
  have hn := congrArg (fun z : DerivedResolution.singlePlus A ⟶ plus X B => z.hom)
    (augmentationPlus_coefficient_naturality X a)
  simp only [ObjectProperty.FullSubcategory.comp_hom] at hn
  have hA : (augmentationPlus X A).hom ≫ injectiveComparison X A = (CompactSupportModel.resolution A).ι' :=
    resolutionToInjective_augmentation _ _ _
  have hB : (augmentationPlus X B).hom ≫ injectiveComparison X B = (CompactSupportModel.resolution B).ι' :=
    resolutionToInjective_augmentation _ _ _
  rw [← Category.assoc, ← hn, Category.assoc, hB, ← Category.assoc, hA,
    injectiveCoefficientMap_augmentation]
  rfl

end WeilConjectures.CurveTrace.Godement.Normalized


