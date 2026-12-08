-- Prove2me | Definitions.hex_b1.hex_88.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_functionField
-- name    : HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_functionField
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:48.639033+00:00
-- url     : https://prove2.me/theorems/b1884fa7-9763-5791-aac6-b5be461bf935
-- title:
--   Function field of a projective variety
-- statement:
--   The subfield generated over $k$ by ratios $x_i/x_j$ of homogeneous coordinates with $x_j$ not in the defining ideal.
-- source:
--   alpo.ge/statements_only, HeightConjecture.lean:97

import Mathlib
import Definitions.hex_e8.hex_1c.Def_HeightConjecture_Arithmetic_AbelianHeights_AbelianVariety_instIsIntegralLeftSchemeToOver

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace HeightConjecture
noncomputable section
namespace Arithmetic.AbelianHeights
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Module
namespace AbelianVariety
variable {F : Type} [Field F]

abbrev functionField (A : AbelianVariety F) : Type := A.toOver.left.functionField


