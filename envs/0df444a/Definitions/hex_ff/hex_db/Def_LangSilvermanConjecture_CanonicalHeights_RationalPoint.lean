-- Prove2me | Definitions.hex_ff.hex_db.Def_LangSilvermanConjecture_CanonicalHeights_RationalPoint
-- name    : LangSilvermanConjecture_CanonicalHeights_RationalPoint
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:46.661389+00:00
-- url     : https://prove2.me/theorems/ffdbd98c-fe0e-5451-ba43-b6f5107e2460
-- title:
--   Rational points of an abelian variety
-- statement:
--   The type of points of an abelian variety over its base field.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:317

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

abbrev RationalPoint (A : AbelianVariety K) : Type := A.points (RingHom.id K)


