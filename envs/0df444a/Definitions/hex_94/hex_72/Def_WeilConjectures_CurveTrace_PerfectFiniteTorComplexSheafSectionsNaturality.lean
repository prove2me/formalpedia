-- Prove2me | Definitions.hex_94.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafSectionsNaturality
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafSectionsNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:03:29.059054+00:00
-- url     : https://prove2.me/theorems/94729485-6b07-5009-b63e-f18eb83098fb
-- title:
--   Naturality of the sections comparison
-- statement:
--   The comparison of global sections of Godement resolutions is natural in the sheaf (`normalizedSheafSectionsComponent_naturality`).
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 1000000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_59.hex_ea.Def_WeilConjectures_CurveTrace_ExtendNaturality
import Definitions.hex_5a.hex_db.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafSectionsComponents

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of the sections comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable (X : Scheme.{0})

theorem normalizedSheafSectionsComponent_naturality
    {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) :
    (normalizedSheafFunctor X ⋙
      (CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).map f ≫
        (normalizedSheafSectionsComponent X H).hom =
      (normalizedSheafSectionsComponent X F).hom ≫ (sectionsFunctor X).map f := by
  rw [normalizedSheafSectionsComponent_hom, normalizedSheafSectionsComponent_hom]
  exact mapExtendIso_naturality (CompactSupportModel.sectionsFunctor (X := X))
    ((Godement.Normalized.complexFunctor X).map f)

end WeilConjectures.CurveTrace.CoefficientComplex


