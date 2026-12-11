-- Prove2me | Definitions.hex_ff.hex_1b.Def_StableMatchingBounds_Numerics_LogApproximation
-- name    : StableMatchingBounds_Numerics_LogApproximation
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:36:21.523614+00:00
-- url     : https://prove2.me/theorems/ff1b36bf-cfd2-510f-a5ab-7f3c32af3eac
-- title:
--   Rational logarithm approximation functions
-- statement:
--   Defines logApproxLower as a truncated rational series after the substitution $u=(z-1)/(z+1)$ and logApproxUpper by adding an explicit rational tail bound. These functions underlie the strict enclosures applied to logarithms of positive rational thresholds greater than one.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Numerics/LogApproximation.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Numerics/LogApproximation.lean#L6-L9, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/Numerics/LogApproximation.lean#L12-L16
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Lemma B.4 (lower rational enclosure expression), PDF page 52, https://arxiv.org/pdf/2611.06604v1#page=52; Lemma B.4 (upper rational enclosure expression), PDF page 52, https://arxiv.org/pdf/2611.06604v1#page=52

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace StableMatchingBounds

/-- 対数の奇数次の級数を p 項で打ち切った有理数下界。 -/
def logApproxLower (p : ℕ) (z : ℚ) : ℚ :=
  let u := (z - 1) / (z + 1)
  2 * ∑ r ∈ Finset.range p, u ^ (2 * r + 1) / (2 * (r : ℚ) + 1)

/-- 打ち切った対数の級数に、残りの項の有理数上界を加える。 -/
def logApproxUpper (p : ℕ) (z : ℚ) : ℚ :=
  let u := (z - 1) / (z + 1)
  logApproxLower p z +
    2 * u ^ (2 * p + 1) / ((2 * (p : ℚ) + 1) * (1 - u ^ 2))

end StableMatchingBounds


