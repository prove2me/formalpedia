-- Prove2me | Definitions.hex_45.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericEval
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormGenericEval
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:25.686878+00:00
-- url     : https://prove2.me/theorems/455ae54f-445d-5a1e-963c-3dddc03f896c
-- title:
--   Evaluation of the generic norm
-- statement:
--   `chartNormGeneric f` on sections over $V$ is the norm of the finite extension of function fields.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_69.hex_19.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGeneric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Evaluation of the generic norm -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f]
  [IsFinite (Spec.map (chartFunctionFieldMap f))]
  [Flat (Spec.map (chartFunctionFieldMap f))]

set_option maxHeartbeats 120000 in
set_option backward.isDefEq.respectTransparency.types false in

theorem chartNormGeneric_eval (V : Y.Etale)
    (z : ToType (((smallEtalePushforward f).obj (Gpush X)).obj.obj (op V))) :
    (chartNormGeneric f).hom.app (op V) z =
      (chartNormGm (Spec.map (chartFunctionFieldMap f))).hom.app
        (op ((smallEtaleBaseChange (genericMap Y)).obj V))
        ((chartNormGenericComparison f).hom.app (op V) z) := rfl

end WeilConjectures.PoincareDuality.TraceFK


