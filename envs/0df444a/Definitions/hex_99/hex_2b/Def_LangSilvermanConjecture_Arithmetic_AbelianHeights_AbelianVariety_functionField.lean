-- Prove2me | Definitions.hex_99.hex_2b.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_functionField
-- name    : LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_functionField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:40.278043+00:00
-- url     : https://prove2.me/theorems/992bfb9e-1f6f-579e-9fa0-f0a766e8bb17
-- title:
--   Function field of a projective variety
-- statement:
--   The subfield generated over $k$ by ratios $x_i/x_j$ of homogeneous coordinates with $x_j$ not in the defining ideal.
-- source:
--   alpo.ge/statements_only, LangSilvermanConjecture.lean:144

import Mathlib
import Definitions.hex_44.hex_9f.Def_LangSilvermanConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsIntegralLeftSchemeToOver

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace LangSilvermanConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

abbrev functionField (A : AbelianVariety F) : Type := A.toOver.left.functionField


