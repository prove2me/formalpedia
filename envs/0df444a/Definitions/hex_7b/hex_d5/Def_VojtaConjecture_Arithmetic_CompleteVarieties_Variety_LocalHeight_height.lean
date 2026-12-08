-- Prove2me | Definitions.hex_7b.hex_d5.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight_height
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight_height
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:49:06.019435+00:00
-- url     : https://prove2.me/theorems/7bd5035b-b119-5ab3-8d8f-8bdff483efd7
-- title:
--   Global height from local heights
-- statement:
--   The height of a point, defined as the finite sum of its local heights over all places divided by the degree of the field extension.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:182

import Mathlib
import Definitions.hex_ad.hex_8b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter
namespace Variety
variable {k : Type} [Field k] (V : Variety k)
variable {V}
namespace LocalHeight
variable (l : V.LocalHeight) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.Point F)

def height : ℝ := (∑ᶠ w, l F P w) / finrank k F


