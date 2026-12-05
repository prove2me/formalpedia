-- Prove2me | Definitions.hex_c9.hex_25.Def_WeilConjectures_CurveTrace_PerfectGodementStrictPullback
-- name    : WeilConjectures_CurveTrace_PerfectGodementStrictPullback
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:35:49.444802+00:00
-- url     : https://prove2.me/theorems/c9256fda-7f2c-58cd-a4a0-dc12e6f0ed66
-- title:
--   Global sections of the Godement complex as bounded-below complexes
-- statement:
--   `sectionsPlus X F`: global sections of the Godement complex of $F$ as a bounded-below complex; `sectionsHomotopyPlusIso`: its homotopy class; `strictSectionsPullback f F`: the map induced by an isomorphism $f$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_87.hex_f5.Def_WeilConjectures_CurveTrace_HomotopyFunctorFactors
import Definitions.hex_1f.hex_a9.Def_WeilConjectures_CurveTrace_PerfectGodementNativePullback
import Definitions.hex_a1.hex_c1.Def_WeilConjectures_CurveTrace_PerfectGodementPulledResolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of the Godement complex as bounded-below complexes -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Global sections of the Godement complex as a bounded-below complex. -/
abbrev sectionsPlus (X : Scheme.{0}) (F : SmallEtaleAbelianSheaf X) :=
  CompactSupportModel.sectionsFunctor.mapCochainComplexPlus.obj (Normalized.plus X F)

/-- The homotopy class of the global sections of the Godement complex. -/
abbrev sectionsHomotopyPlusIso (X : Scheme.{0}) (F : SmallEtaleAbelianSheaf X) :=
  functorHomotopyPlusIso CompactSupportModel.sectionsFunctor (Normalized.plus X F)

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (F : SmallEtaleAbelianSheaf Y)

/-- The map of Godement global sections induced by an isomorphism. -/
def strictSectionsPullback : sectionsPlus Y F ⟶ sectionsPlus X ((smallEtalePullback f).obj F) :=
  ObjectProperty.homMk (X := sectionsPlus Y F) (Y := sectionsPlus X ((smallEtalePullback f).obj F))
    ((NatTrans.mapHomologicalComplex (sectionsPullback f) (ComplexShape.up ℤ)).app
        (Normalized.extended Y F) ≫
      ((Functor.mapHomologicalComplexCompIso (Iso.refl (pulledSectionsFunctor f))
        (ComplexShape.up ℤ)).app (Normalized.extended Y F)).inv ≫
      (CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (mapExtendIso (smallEtalePullback f) (Normalized.complex Y F)).hom ≫
      (CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (extendMap (normalizedComplexBaseChange f F) ComplexShape.embeddingUpNat))

end WeilConjectures.CurveTrace.Godement


