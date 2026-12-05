-- Prove2me | Definitions.hex_69.hex_19.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGeneric
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormGeneric
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:44.900338+00:00
-- url     : https://prove2.me/theorems/6919f4d9-b31e-5094-b901-7027d1ee7638
-- title:
--   The norm on functions of the generic fibre
-- statement:
--   `chartFunctionFieldMap f`: the map of function fields; `chartNormGeneric f`: the norm $f_*\mathcal K_X^\times\to\mathcal K_Y^\times$ on the pushforward of the sheaf of nonzero rational functions.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_d1.Def_WeilConjectures_Etale_DivisorSheafMap
import Definitions.hex_ee.hex_83.Def_WeilConjectures_Etale_FunctorialitySections
import Definitions.hex_c6.hex_4b.Def_WeilConjectures_PoincareDuality_TraceFKChartNormEtaleBaseChange
import Definitions.hex_79.hex_04.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGenericRestriction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm on functions of the generic fibre -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsDominant f]

private theorem chart_genericPoint_map : f (genericPoint X) = genericPoint Y := by
  apply IsGenericPoint.eq _ (genericPoint_spec Y)
  simpa only [Set.image_univ, f.denseRange.closure_range] using
    (genericPoint_spec X).image f.continuous

/-- The map of function fields induced by `f`. -/
def chartFunctionFieldMap : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq (chart_genericPoint_map f)) ≫
    f.stalkMap (genericPoint X)

theorem chart_genericMap_comm :
    genericMap X ≫ f = Spec.map (chartFunctionFieldMap f) ≫ genericMap Y := by
  rw [genericMap, genericMap, ← Scheme.SpecMap_stalkMap_fromSpecStalk, chartFunctionFieldMap,
    Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk]

/-- The pushforward of rational functions, through the generic fibre. -/
def chartNormGenericComparison :
    (smallEtalePushforward f).obj (Gpush X) ⟶
      (smallEtalePushforward (genericMap Y)).obj
        ((smallEtalePushforward (Spec.map (chartFunctionFieldMap f))).obj
          (Gm (Spec X.functionField))) :=
  chartNormSquareComparison (chart_genericMap_comm f) (Gm (Spec X.functionField))

/-- The norm on rational functions `f_* K_X^× ⟶ K_Y^×`. -/
def chartNormGeneric [IsFinite (Spec.map (chartFunctionFieldMap f))]
    [Flat (Spec.map (chartFunctionFieldMap f))] :
    (smallEtalePushforward f).obj (Gpush X) ⟶ Gpush Y :=
  chartNormGenericComparison f ≫ (smallEtalePushforward (genericMap Y)).map
    (chartNormGm (Spec.map (chartFunctionFieldMap f)))

end WeilConjectures.PoincareDuality.TraceFK


