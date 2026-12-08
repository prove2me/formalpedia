-- Prove2me | Definitions.hex_91.hex_4d.Def_EffectiveFaltings_AbelianSetting_AbelianVariety_Point_v2
-- name    : EffectiveFaltings_AbelianSetting_AbelianVariety_Point_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:48.652012+00:00
-- url     : https://prove2.me/theorems/914da6d9-b5c2-53fc-a266-d71a24ad9288
-- title:
--   Points of an abelian variety over a ring
-- statement:
--   The type of morphisms from $\operatorname{Spec} R$ to the abelian variety, over $\operatorname{Spec} F$, for a ring $R$ with a map from the base field $F$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltings.lean:33

import Mathlib
import Definitions.hex_2f.hex_cf.Def_Common_AbelianSetting_specMap
import Definitions.hex_5f.hex_62.Def_EffectiveFaltings_AbelianSetting_AbelianVariety_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltings
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix
variable {K : Common.AbelianSetting.Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}
namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  Over.mk (Common.AbelianSetting.specMap i) ⟶ A.X


