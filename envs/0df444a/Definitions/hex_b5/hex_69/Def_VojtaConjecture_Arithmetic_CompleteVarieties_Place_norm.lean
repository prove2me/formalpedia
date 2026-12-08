-- Prove2me | Definitions.hex_b5.hex_69.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place_norm
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Place_norm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:32.76483+00:00
-- url     : https://prove2.me/theorems/b5694257-e81f-534c-8d1d-be351edd4725
-- title:
--   Norm at a place
-- statement:
--   The absolute value at a place, raised to the local multiplicity at infinite places.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:75

import Mathlib
import Definitions.hex_b5.hex_9d.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter
namespace Place
variable {F : Type} [Field F] [NumberField F]

def norm : Place F → F → ℝ
  | .inl v, x => v x ^ v.mult
  | .inr v, x => v x


