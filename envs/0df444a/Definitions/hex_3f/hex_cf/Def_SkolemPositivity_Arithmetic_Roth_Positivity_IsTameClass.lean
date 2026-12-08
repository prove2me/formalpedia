-- Prove2me | Definitions.hex_3f.hex_cf.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsTameClass
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_IsTameClass
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:51:22.211565+00:00
-- url     : https://prove2.me/theorems/3fcffbe3-17bf-5080-adfe-480894db3a15
-- title:
--   Tame class
-- statement:
--   A predicate that a class is stable, oscillating, has dominant count at most 5 or equal to 7, or has count 6 and is not critical for 7.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:107

import Mathlib
import Definitions.hex_c1.hex_10.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsCriticalClass
import Definitions.hex_19.hex_d8.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsOscillatingClass
import Definitions.hex_4c.hex_08.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsStableClass
import Definitions.hex_a2.hex_d4.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantCount

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Polynomial

def IsTameClass {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  IsStableClass β Q ∨ IsOscillatingClass β Q ∨ dominantCount β Q ≤ 5 ∨ dominantCount β Q = 7 ∨
    (dominantCount β Q = 6 ∧ ¬IsCriticalClass 7 β Q)


