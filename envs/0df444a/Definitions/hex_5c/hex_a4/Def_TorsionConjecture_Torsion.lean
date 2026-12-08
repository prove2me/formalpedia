-- Prove2me | Definitions.hex_5c.hex_a4.Def_TorsionConjecture_Torsion
-- name    : TorsionConjecture_Torsion
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:53:54.352291+00:00
-- url     : https://prove2.me/theorems/5ca476e3-2863-50fd-af53-768001046911
-- title:
--   Uniform torsion bound
-- statement:
--   For number fields of degree at most $d$ and abelian varieties of dimension at most $g$, the torsion point counts are bounded by the explicit torsion bound.
-- source:
--   alpo.ge/statements_only, TorsionConjecture.lean:81

import Mathlib
import Definitions.hex_ba.hex_70.Def_TorsionConjecture_AbelianSetting_AbelianVariety_dimension_v2
import Definitions.hex_59.hex_fd.Def_TorsionConjecture_TorsionPoints_TorsionCM_v2
import Definitions.hex_26.hex_3e.Def_TorsionConjecture_TorsionPoints_bound_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace TorsionConjecture

open AbelianSetting Module in
def Torsion : Prop := ∀ g d (K : Common.AbelianSetting.Ground) [NumberField K] (A : AbelianVariety K), finrank ℚ K ≤ d → A.dimension ≤ g →
  TorsionPoints.TorsionCM (TorsionPoints.bound g d) A


