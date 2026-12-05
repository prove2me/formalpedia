-- Prove2me | Definitions.hex_77.hex_0d.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedFactors
-- name    : WeilConjectures_CurveTrace_PerfectNormalizedDerivedFactors
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:43.924285+00:00
-- url     : https://prove2.me/theorems/770dc701-ab09-5414-9c5e-a11301329f30
-- title:
--   A factorization of the Godement comparison
-- statement:
--   The identification of $R\Gamma$ with global sections of the Godement resolution factors through the comparison of right derived functors computed with a resolution and the quotient to the derived category (`derivedGlobalSectionsIso_factor`).
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_64.hex_7e.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerivedNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A factorization of the Godement comparison -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement.Normalized

variable (X : Scheme.{0}) (F : SmallEtaleAbelianSheaf X)

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

theorem derivedGlobalSectionsIso_factor :
    derivedGlobalSectionsIso X F =
      DerivedCategory.Plus.ι.mapIso (nativeDerivedComparison X F) ≪≫
        (DerivedCategory.quotientCompQhIso Ab.{1}).app (sections X F) := by
  rfl

end WeilConjectures.CurveTrace.Godement.Normalized


