-- Prove2me | Definitions.hex_5a.hex_db.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafSectionsComponents
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafSectionsComponents
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:49:28.64136+00:00
-- url     : https://prove2.me/theorems/5adb17c7-dc4a-5893-9e22-46f9039f2c72
-- title:
--   Components of the sections comparison
-- statement:
--   The components of the comparison of global sections of Godement resolutions are the extension isomorphisms (`normalizedSheafSectionsComponent_hom`).
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 1000000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_11.hex_aa.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafSectionsObjects

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Components of the sections comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
variable (X : Scheme.{0})

theorem normalizedSheafSectionsComponent_hom (F : SmallEtaleAbelianSheaf X) :
    (normalizedSheafSectionsComponent X F).hom =
      (mapExtendIso CompactSupportModel.sectionsFunctor (Godement.Normalized.complex X F)).hom := rfl

end WeilConjectures.CurveTrace.CoefficientComplex


