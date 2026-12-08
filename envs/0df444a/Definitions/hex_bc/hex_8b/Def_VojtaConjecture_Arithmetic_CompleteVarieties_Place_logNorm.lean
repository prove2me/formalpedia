-- Prove2me | Definitions.hex_bc.hex_8b.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Place_logNorm
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Place_logNorm
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:28.621479+00:00
-- url     : https://prove2.me/theorems/bc8ba646-2eed-50f7-ac82-2ffd9cee9920
-- title:
--   Log norm of a place
-- statement:
--   Zero at infinite places, and the log of the norm of the maximal ideal at finite places.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:79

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

def logNorm : Place F → ℝ
  | .inl _ => 0
  | .inr v => Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)


