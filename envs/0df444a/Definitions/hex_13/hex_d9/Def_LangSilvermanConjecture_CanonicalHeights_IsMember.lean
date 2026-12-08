-- Prove2me | Definitions.hex_13.hex_d9.Def_LangSilvermanConjecture_CanonicalHeights_IsMember
-- name    : LangSilvermanConjecture_CanonicalHeights_IsMember
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:19.02464+00:00
-- url     : https://prove2.me/theorems/13d93fc8-58da-5e3f-9e6f-cd266b4a447c
-- title:
--   Point lies in an open set
-- statement:
--   A predicate that a point of an abelian variety over a ring maps into a given open subset of the underlying scheme.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:304

import Mathlib
import Definitions.hex_84.hex_42.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_points
import Definitions.hex_df.hex_51.Def_LangSilvermanConjecture_CanonicalHeights_Ground

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace CanonicalHeights
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Module Filter Additive Arithmetic.AbelianHeights
open Arithmetic.AbelianHeights.AbelianVariety (sectionValue)
variable {K : Ground} {A : AbelianVariety K} {m r : ℕ}

def IsMember {R : Type} [CommRing R] {i : K →+* R} (P : A.points i) (U : A.toOver.left.Opens) : Prop := ⊤ ≤ (toMul P).left ⁻¹ᵁ U


