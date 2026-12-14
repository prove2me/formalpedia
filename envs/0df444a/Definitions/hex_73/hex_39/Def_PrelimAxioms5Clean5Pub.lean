-- Prove2me | Definitions.hex_73.hex_39.Def_PrelimAxioms5Clean5Pub
-- name    : PrelimAxioms5Clean5Pub
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T02:10:44.674578+00:00
-- url     : https://prove2.me/theorems/733943d2-b71d-543b-9616-f61b11f28497
-- title:
--   PrelimAxioms5Clean5 (public mirror)
-- statement:
--   Public mirror of axiom-free definition pack PrelimAxioms5Clean5 for verify import.
-- source:
--   https://github.com/calr3/ternary-goldbach

import Mathlib
import Definitions.hex_3d.hex_61.Def_TG2_Circle
set_option maxHeartbeats 4000000
open MeasureTheory
open scoped BigOperators Classical
open Real Finset
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach.Prelim

/-- Ramaré Möbius sum bound, from `Fact RamareMoebius`. -/
theorem ramare_moebius [h : Fact RamareMoebius] {x : ℝ} (hx : 11815 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x :=
  h.out x hx

end TernaryGoldbach.Prelim


