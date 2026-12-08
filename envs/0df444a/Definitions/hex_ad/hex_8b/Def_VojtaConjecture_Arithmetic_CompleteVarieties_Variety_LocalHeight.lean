-- Prove2me | Definitions.hex_ad.hex_8b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_LocalHeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:25.473577+00:00
-- url     : https://prove2.me/theorems/ad8bbd95-853d-5f81-a333-6556d5cd5fad
-- title:
--   Local height system
-- statement:
--   The type of local height functions: a real value for each number field extension, point over it, and place.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:169

import Mathlib
import Definitions.hex_b5.hex_9d.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place
import Definitions.hex_6f.hex_4a.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_Point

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

variable (V) in
def LocalHeight : Type 1 := ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], V.Point F → Place F → ℝ


