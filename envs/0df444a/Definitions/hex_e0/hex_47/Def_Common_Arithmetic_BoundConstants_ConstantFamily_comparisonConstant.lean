-- Prove2me | Definitions.hex_e0.hex_47.Def_Common_Arithmetic_BoundConstants_ConstantFamily_comparisonConstant
-- name    : Common_Arithmetic_BoundConstants_ConstantFamily_comparisonConstant
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:13.658324+00:00
-- url     : https://prove2.me/theorems/e0475286-cd85-5bdb-8f86-545933e0810f
-- title:
--   Comparison constant
-- statement:
--   An explicit natural number built from $b$, $n$, $k$ by a chain of arithmetic definitions with large powers.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:328 (identical copy shared by EffectiveFaltingsCosets.lean, FueterPolyaConjecture.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.BoundConstants.ConstantFamily

def comparisonConstant (b n k : ℕ) : ℕ :=
  let E := 100 * (b + 1) * k * (10 ^ 4 * b ^ 2 * (2 * b) ^ b * k + 1)
  let Ab := 4 * n * (5 + (b + 2) * E + 2 * b)
  let H := (3 ^ (25 + b) * E ^ (b + 2)) ^ (8 * n ^ 2)
  let Y := 7 * n * H * b * E ^ 3 * Ab ^ 2
  100 * b * n * E ^ 3 * Ab * Y ^ (2 * b) + 100


