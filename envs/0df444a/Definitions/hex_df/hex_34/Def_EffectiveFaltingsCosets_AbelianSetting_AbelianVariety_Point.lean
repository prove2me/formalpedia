-- Prove2me | Definitions.hex_df.hex_34.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Point
-- name    : EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Point
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:44.136556+00:00
-- url     : https://prove2.me/theorems/df3448c6-8019-5b60-9e68-f08105e75f6d
-- title:
--   Points of an abelian variety over a ring
-- statement:
--   The type of morphisms from $\operatorname{Spec} R$ to the abelian variety, over $\operatorname{Spec} F$, for a ring $R$ with a map from the base field $F$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:33

import Mathlib
import Definitions.hex_2f.hex_cf.Def_Common_AbelianSetting_specMap
import Definitions.hex_8f.hex_0b.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix
variable {K : Common.AbelianSetting.Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}
namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type :=
  Over.mk (Common.AbelianSetting.specMap i) ⟶ A.X


