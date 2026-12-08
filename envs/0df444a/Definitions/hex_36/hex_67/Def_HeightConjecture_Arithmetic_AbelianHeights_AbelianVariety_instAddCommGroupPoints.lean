-- Prove2me | Definitions.hex_36.hex_67.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAddCommGroupPoints
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAddCommGroupPoints
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:38.780474+00:00
-- url     : https://prove2.me/theorems/366741e0-55da-587b-8b7f-b75ecc520c97
-- title:
--   Points form an additive commutative group
-- statement:
--   Instance giving the points of an abelian variety over a ring the structure of an additive commutative group.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:80

import Mathlib
import Definitions.hex_d2.hex_d0.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsCommMonObjOverSchemeSpecOfToOver
import Definitions.hex_1e.hex_05.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_points

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

open MonObj in
instance (A : AbelianVariety F) {R : Type} [CommRing R] (i : F →+* R) : AddCommGroup (A.points i) :=
  inferInstanceAs (AddCommGroup (Additive (Common.Arithmetic.AbelianHeights.AbelianVariety.specOver i ⟶ A.toOver)))


