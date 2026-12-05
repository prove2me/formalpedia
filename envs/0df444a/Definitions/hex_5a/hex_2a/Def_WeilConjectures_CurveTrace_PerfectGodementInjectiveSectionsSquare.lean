-- Prove2me | Definitions.hex_5a.hex_2a.Def_WeilConjectures_CurveTrace_PerfectGodementInjectiveSectionsSquare
-- name    : WeilConjectures_CurveTrace_PerfectGodementInjectiveSectionsSquare
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:45:47.205917+00:00
-- url     : https://prove2.me/theorems/5a2ada63-6a66-5963-b6b9-68818bdf6608
-- title:
--   Global sections of the two comparisons agree up to homotopy
-- statement:
--   For an isomorphism of schemes $f:X\to Y$: `injectiveComparison_sections_pullback_homotopy`: on global sections, pulling back the Godement complex and then comparing with injective resolutions agrees up to homotopy with comparing first.
--
--   **Formalization Note.** Declarations of this bundle carry a local limit `set_option maxHeartbeats 600000 in`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c0.hex_69.Def_WeilConjectures_CurveTrace_PerfectGodementInjectivePullbackHomotopy
import Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
import Definitions.hex_7b.hex_da.Def_WeilConjectures_CurveTrace_PerfectHomotopyPullbackFactors
import Definitions.hex_d6.hex_42.Def_WeilConjectures_CurveTrace_PerfectInjectiveSectionsPullback
import Definitions.hex_55.hex_80.Def_WeilConjectures_CurveTrace_PullbackHomotopyNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of the two comparisons agree up to homotopy -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (A : SmallEtaleAbelianSheaf Y)

set_option maxHeartbeats 600000 in
/-- The homotopy between the two comparisons on global sections. -/
def injectiveComparison_sections_pullback_homotopy :
    Homotopy
      ((strictSectionsPullback f A).hom ≫
        ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Normalized.injectiveComparison X ((smallEtalePullback f).obj A)))
      (((CompactSupportModel.sectionsFunctor (X := Y)).mapHomologicalComplex (ComplexShape.up ℤ)).map
          (Normalized.injectiveComparison Y A) ≫ injectiveSectionsPullback f A) := by
  have hh := injectiveComparison_pullback_homotopy f A
  rw [injectivePullbackOnPulledResolution_factor] at hh
  exact pullbackHomotopy_sections_square_native
    (CompactSupportModel.sectionsFunctor (X := Y)) (smallEtalePullback f)
    (CompactSupportModel.sectionsFunctor (X := X))
    (K := Normalized.extended Y A)
    (P := (CompactSupportModel.resolution A).cochainComplex)
    (L := pulledNormalizedExtended f A)
    (H := Normalized.extended X ((smallEtalePullback f).obj A))
    (Q := (CompactSupportModel.resolution ((smallEtalePullback f).obj A)).cochainComplex)
    (mapExtendIso (smallEtalePullback f) (Normalized.complex Y A))
    (pulledNormalizedComparisonPlus f A).hom (Normalized.injectiveComparison Y A)
    (Normalized.injectiveComparison X ((smallEtalePullback f).obj A))
    (injectivePullbackCoefficientMap f A) hh (sectionsPullback f)

end WeilConjectures.CurveTrace.Godement


