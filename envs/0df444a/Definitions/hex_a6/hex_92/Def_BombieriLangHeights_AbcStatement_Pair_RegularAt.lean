-- Prove2me | Definitions.hex_a6.hex_92.Def_BombieriLangHeights_AbcStatement_Pair_RegularAt
-- name    : BombieriLangHeights_AbcStatement_Pair_RegularAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:40:51.98652+00:00
-- url     : https://prove2.me/theorems/a69275ec-aee4-5c43-9b60-1ceef9556e62
-- title:
--   Regularity at a prime of a chart
-- statement:
--   Holds when $y$ times some element outside the prime lies in the chart.
-- source:
--   alpo.ge/statements_only, BombieriLangHeights.lean:93

import Mathlib
import Definitions.hex_c6.hex_c7.Def_BombieriLangHeights_AbcStatement_Pair_chart

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BombieriLangHeights
namespace AbcStatement
open NumberField Height IsDedekindDomain Real Module MvPolynomial
namespace Pair
variable (P : Pair)

def RegularAt (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chart b)) (y : P.K) : Prop :=
  ∃ s : P.chart b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.chart b


