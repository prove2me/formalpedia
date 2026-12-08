-- Prove2me | Definitions.hex_a2.hex_e0.Def_AbcInequalityRationals_AbcStatement_naturalRadical_v2
-- name    : AbcInequalityRationals_AbcStatement_naturalRadical_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:27.247961+00:00
-- url     : https://prove2.me/theorems/a2e083de-f345-5631-be5e-c7ebe7219d4e
-- title:
--   Radical of a natural number
-- statement:
--   The product of the distinct prime factors of a natural number.
-- source:
--   alpo.ge/statements_only, AbcInequalityRationals.lean:15

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace AbcInequalityRationals
section
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module

def naturalRadical (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p


