-- Prove2me | Definitions.hex_64.hex_7e.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedNaturality
-- name    : WeilConjectures_CurveTrace_PerfectNormalizedDerivedNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:32.35619+00:00
-- url     : https://prove2.me/theorems/647eb9ce-4fb9-5142-8b14-70eb2d45ec1f
-- title:
--   Derived global sections through the Godement resolution
-- statement:
--   `nativeDerivedComparison X F`: the comparison of $R\Gamma(X,F)$ with the image of the Godement resolution, from the acyclicity of its terms.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived global sections through the Godement resolution -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0})

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

local instance normalizedNaturalityUnit (F : SmallEtaleAbelianSheaf X) :
    IsIso (CompactSupportModel.sectionsFunctor.rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient.{1, 2} (SmallEtaleAbelianSheaf X)).obj (plus X F))) :=
  isIso_rightDerivedFunctorPlusUnit_preadditiveCoyoneda (integralSheaf X)
    (plus X F) 0 (extended_acyclic X F)

/-- Derived global sections compared with the Godement resolution. -/
abbrev nativeDerivedComparison (F : SmallEtaleAbelianSheaf X) :=
  DerivedResolution.viaResolutionPlusIso.{1, 2, 1, 2, 2, 2}
    (C := SmallEtaleAbelianSheaf X) (D := Ab.{1}) (plus X F) (augmentationPlus X F)
    (CompactSupportModel.sectionsFunctor (X := X))

end WeilConjectures.CurveTrace.Godement.Normalized


