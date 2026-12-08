-- Prove2me | Definitions.hex_46.hex_96.Def_VojtaConjecture_Arithmetic_CompleteVarieties_factorial
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_factorial
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:17.131507+00:00
-- url     : https://prove2.me/theorems/4696ab95-ef0b-5fbe-a470-9d9a1cc150a7
-- title:
--   Factorial as a positive integer
-- statement:
--   The factorial of a natural number, packaged as a positive natural number.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:202

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
namespace Arithmetic.CompleteVarieties

def factorial (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩


