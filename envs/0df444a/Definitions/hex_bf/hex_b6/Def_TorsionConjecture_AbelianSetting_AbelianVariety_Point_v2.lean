-- Prove2me | Definitions.hex_bf.hex_b6.Def_TorsionConjecture_AbelianSetting_AbelianVariety_Point_v2
-- name    : TorsionConjecture_AbelianSetting_AbelianVariety_Point_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:54.290575+00:00
-- url     : https://prove2.me/theorems/bfb669b2-2765-5f48-b17c-e804dcfc0ec7
-- title:
--   Points of an abelian variety over a ring
-- statement:
--   The type of morphisms from $\operatorname{Spec} R$ to the abelian variety, over $\operatorname{Spec} F$, for a ring $R$ with a map from the base field $F$.
-- source:
--   alpo.ge/statements_only, TorsionConjecture.lean:27

import Mathlib
import Definitions.hex_2f.hex_cf.Def_Common_AbelianSetting_specMap
import Definitions.hex_ce.hex_47.Def_TorsionConjecture_AbelianSetting_AbelianVariety_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace TorsionConjecture
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix
variable {K : Common.AbelianSetting.Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}
namespace AbelianVariety

abbrev Point {F : Type} [Field F] (A : AbelianVariety F) (i : F →+* R) : Type := Over.mk (Common.AbelianSetting.specMap i) ⟶ A.X


