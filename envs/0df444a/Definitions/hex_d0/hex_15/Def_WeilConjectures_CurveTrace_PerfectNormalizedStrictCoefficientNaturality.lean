-- Prove2me | Definitions.hex_d0.hex_15.Def_WeilConjectures_CurveTrace_PerfectNormalizedStrictCoefficientNaturality
-- name    : WeilConjectures_CurveTrace_PerfectNormalizedStrictCoefficientNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:01:38.700291+00:00
-- url     : https://prove2.me/theorems/d0158efa-8b9d-5649-a630-02af5a502958
-- title:
--   The Godement computation of $R\Gamma$ is natural
-- statement:
--   For $a:F\to H$, $R\Gamma(a)$ corresponds to the map of global sections of Godement resolutions (`derivedGlobalSectionsIso_coefficient`).
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_61.hex_79.Def_WeilConjectures_CurveTrace_PerfectAcyclicStrictCoefficient
import Definitions.hex_77.hex_0d.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedFactors

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement computation of $R\Gamma$ is natural -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.Godement.Normalized
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (X : Scheme.{0}) {F H : SmallEtaleAbelianSheaf X} (a : F ⟶ H)
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale WeilConjectures.Etale.hasDerivedCategoryAb normalizedNaturalityUnit

theorem derivedGlobalSectionsIso_coefficient :
    DerivedCategory.Plus.ι.map (CompactSupportModel.derivedGlobalSections.map
      (DerivedCategory.Plus.Q.map (singleCoefficientMap X a))) ≫ (derivedGlobalSectionsIso X H).hom =
    (derivedGlobalSectionsIso X F).hom ≫ DerivedCategory.Q.map
      (CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.map (plusCoefficientMap X a)).hom := by
  rw [derivedGlobalSectionsIso_factor, derivedGlobalSectionsIso_factor]
  exact DerivedResolution.viaResolutionPlusIso_coefficient_strict (plus X F) (plus X H)
    (augmentationPlus X F) (augmentationPlus X H) (singleCoefficientMap X a)
    (plusCoefficientMap X a) (augmentationPlus_coefficient_naturality X a).symm
    CompactSupportModel.sectionsFunctor
end WeilConjectures.CurveTrace.Godement.Normalized


