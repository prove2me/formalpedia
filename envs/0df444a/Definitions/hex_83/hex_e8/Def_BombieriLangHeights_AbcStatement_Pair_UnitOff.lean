-- Prove2me | Definitions.hex_83.hex_e8.Def_BombieriLangHeights_AbcStatement_Pair_UnitOff
-- name    : BombieriLangHeights_AbcStatement_Pair_UnitOff
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:19.450269+00:00
-- url     : https://prove2.me/theorems/83e8c360-495a-511f-9ea7-a4bb5a847762
-- title:
--   Unit away from a prime
-- statement:
--   Holds when $u$ is nonzero and, for each polynomial, some power times $u$ and times $u^{-1}$ is regular at the prime.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:96

import Mathlib
import Definitions.hex_a6.hex_92.Def_BombieriLangHeights_AbcStatement_Pair_RegularAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module MvPolynomial
namespace Pair
variable (P : Pair)

def UnitOff (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ, P.RegularAt b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.RegularAt b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u⁻¹)


