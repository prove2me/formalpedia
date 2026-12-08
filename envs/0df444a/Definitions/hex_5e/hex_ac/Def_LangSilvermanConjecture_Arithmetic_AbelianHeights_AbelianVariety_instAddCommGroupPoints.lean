-- Prove2me | Definitions.hex_5e.hex_ac.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAddCommGroupPoints
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instAddCommGroupPoints
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:55.336533+00:00
-- url     : https://prove2.me/theorems/5eaca358-b8d8-57b6-b52b-f98f458ce977
-- title:
--   Points form an additive commutative group
-- statement:
--   Instance giving the points of an abelian variety over a ring the structure of an additive commutative group.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:126

import Mathlib
import Definitions.hex_73.hex_19.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsCommMonObjOverSchemeSpecOfToOver
import Definitions.hex_84.hex_42.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_points

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

open MonObj in

instance (A : AbelianVariety F) {R : Type} [CommRing R] (i : F →+* R) : AddCommGroup (A.points i) :=
  inferInstanceAs (AddCommGroup (Additive (Common.Arithmetic.AbelianHeights.AbelianVariety.specOver i ⟶ A.toOver)))


