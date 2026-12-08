-- Prove2me | Definitions.hex_ba.hex_70.Def_TorsionConjecture_AbelianSetting_AbelianVariety_dimension_v2
-- name    : TorsionConjecture_AbelianSetting_AbelianVariety_dimension_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:57.238804+00:00
-- url     : https://prove2.me/theorems/ba703c0d-bde8-5752-b9d2-53fd6e413bcf
-- title:
--   Dimension of an abelian variety
-- statement:
--   The Krull dimension of the underlying scheme of an abelian variety, as a natural number.
-- source:
--   alpo.ge/statements_only, TorsionConjecture.lean:31

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Common_AbelianSetting_Ground
import Definitions.hex_ce.hex_47.Def_TorsionConjecture_AbelianSetting_AbelianVariety_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace TorsionConjecture
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix
variable {K : Common.AbelianSetting.Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}
namespace AbelianVariety
variable (A : AbelianVariety K)

noncomputable def dimension : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat


