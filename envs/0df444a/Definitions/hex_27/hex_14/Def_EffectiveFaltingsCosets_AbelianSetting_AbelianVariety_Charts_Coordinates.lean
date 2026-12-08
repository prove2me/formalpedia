-- Prove2me | Definitions.hex_27.hex_14.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts_Coordinates
-- name    : EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts_Coordinates
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:45.689364+00:00
-- url     : https://prove2.me/theorems/271400f9-2e23-5acc-bbff-782afd7629f5
-- title:
--   Chart coordinates of a point
-- statement:
--   A predicate saying a vector $y$ gives coordinates of a point $P$ in some chart: it is a unit multiple of the chart ratios of $P$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:53

import Mathlib
import Definitions.hex_cb.hex_b4.Def_EffectiveFaltingsCosets_AbelianSetting_AbelianVariety_Charts

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltingsCosets
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix
variable {K : Common.AbelianSetting.Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}
namespace AbelianVariety
variable (A : AbelianVariety K)

def Charts.Coordinates {A : AbelianVariety K} (c : A.Charts m)
    (P : A.Point (algebraMap K Common.AbelianSetting.Algebraic))
    (y : Fin m → Common.AbelianSetting.Algebraic) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * Common.AbelianSetting.value P.left _ (c.ratio j i)


