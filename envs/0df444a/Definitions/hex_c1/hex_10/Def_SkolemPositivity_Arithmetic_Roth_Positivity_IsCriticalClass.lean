-- Prove2me | Definitions.hex_c1.hex_10.Def_SkolemPositivity_Arithmetic_Roth_Positivity_IsCriticalClass
-- name    : SkolemPositivity_Arithmetic_Roth_Positivity_IsCriticalClass
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:46:46.398118+00:00
-- url     : https://prove2.me/theorems/c11065da-feef-5907-a1c3-68ad5038b1a1
-- title:
--   Critical class
-- statement:
--   A predicate that the dominant part has a specific shape involving unit-modulus numbers and constants with $|B| < cA$.
-- source:
--   alpo.ge/statements_only, SkolemPositivity.lean:102

import Mathlib
import Definitions.hex_97.hex_e7.Def_SkolemPositivity_Arithmetic_Roth_Positivity_dominantPart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace SkolemPositivity
noncomputable section
namespace Arithmetic.Roth.Positivity
open Polynomial

def IsCriticalClass (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), dominantPart β Q x m =
      dominantModulus β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)


