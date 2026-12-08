-- Prove2me | Definitions.hex_ea.hex_04.Def_AbcInequalityRationals_AbcStatement_NaturalInequalityAt_v2
-- name    : AbcInequalityRationals_AbcStatement_NaturalInequalityAt_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:38:28.808699+00:00
-- url     : https://prove2.me/theorems/ea044b73-b56a-55be-ba24-63191391fc7a
-- title:
--   Natural number abc inequality with parameters
-- statement:
--   For coprime positive $a,b$ with $a+b=c$, asserts $c \le K\,\mathrm{rad}(abc)^{1+\varepsilon}$.
-- source:
--   alpo.ge/statements_only, AbcInequalityRationals.lean:17

import Mathlib
import Definitions.hex_a2.hex_e0.Def_AbcInequalityRationals_AbcStatement_naturalRadical_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace AbcInequalityRationals
section
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module

def NaturalInequalityAt (ε K : ℝ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → (c : ℝ) ≤ K * (naturalRadical (a * b * c) : ℝ) ^ (1 + ε)


