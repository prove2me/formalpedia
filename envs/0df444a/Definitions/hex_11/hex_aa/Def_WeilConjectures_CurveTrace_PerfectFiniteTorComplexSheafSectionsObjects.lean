-- Prove2me | Definitions.hex_11.hex_aa.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafSectionsObjects
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafSectionsObjects
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:48:28.951684+00:00
-- url     : https://prove2.me/theorems/11aaa8a2-eab1-5878-a65f-7c6950bf621e
-- title:
--   The sections comparison on one sheaf
-- statement:
--   `normalizedSheafSectionsComponent X F`: global sections of the extended Godement resolution of $F$ are the extension of the global sections of its Godement complex.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 1000000`.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1a.hex_09.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBicomplex
import Definitions.hex_35.hex_b4.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSingleSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The sections comparison on one sheaf -/

noncomputable section
set_option autoImplicit false
open CategoryTheory HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable (X : Scheme.{0})

/-- Global sections of the extended Godement resolution of one sheaf. -/
def normalizedSheafSectionsComponent (F : SmallEtaleAbelianSheaf X) :
    (normalizedSheafFunctor X ⋙
      (CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj F ≅
        (sectionsFunctor X).obj F := by
  dsimp only [normalizedSheafFunctor, Functor.comp_obj, Godement.Normalized.complexFunctor]
  exact (sectionsComparisonIso X F).symm

end WeilConjectures.CurveTrace.CoefficientComplex


