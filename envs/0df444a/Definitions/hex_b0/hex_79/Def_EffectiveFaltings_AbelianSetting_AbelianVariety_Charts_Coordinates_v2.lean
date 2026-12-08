-- Prove2me | Definitions.hex_b0.hex_79.Def_EffectiveFaltings_AbelianSetting_AbelianVariety_Charts_Coordinates_v2
-- name    : EffectiveFaltings_AbelianSetting_AbelianVariety_Charts_Coordinates_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:48:49.329036+00:00
-- url     : https://prove2.me/theorems/b0791d17-f82f-52b1-9fbf-717caa304b7f
-- title:
--   Chart coordinates of a point
-- statement:
--   A predicate saying a vector $y$ gives coordinates of a point $P$ in some chart: it is a unit multiple of the chart ratios of $P$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltings.lean:53

import Mathlib
import Definitions.hex_8f.hex_5b.Def_EffectiveFaltings_AbelianSetting_AbelianVariety_Charts_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveFaltings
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


