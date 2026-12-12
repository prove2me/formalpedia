-- Prove2me | solution 1 for HypercubeBirkhoffGapV3.two_corner_cosh_envelope_and_exact_sandwich
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:28:16.459634+00:00
-- url     : https://prove2.me/submissions/51472564-878a-4c90-899d-e809f37d8b36

import Mathlib
import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ

open HypercubeBirkhoffGapV3

theorem solution
    (dn dd cn cd A B E : Int)
    (hdd : 0 < dd) (hd1 : dd ≤ dn) (hcd : 0 < cd) (hdc : dn * cd ≤ cn * dd)
    (hB : 0 < B) (hBA : B < A) (hE : 0 < E) :
    (dn * dn + dd * dd) * (cn * cd) ≤ (cn * cn + cd * cd) * (dn * dd) ∧
    A * (A + E - B) = (A - B) * (A + E) + B * E ∧
    (A - B) * (A + E) + B * E < (A - B) * (A + E) + A * E ∧
    0 < A * (A + E) := by
  refine ⟨?_, by ring, ?_, ?_⟩
  · have h1 : dd * (cn - cd) ≥ 0 := by nlinarith [mul_le_mul_of_nonneg_right hd1 hcd.le]
    have h2 : cn - cd ≥ 0 := by
      by_contra hc
      push Not at hc
      nlinarith [mul_pos hdd (by omega : (0:Int) < cd - cn)]
    have h3 : cn * dn - cd * dd ≥ 0 := by
      nlinarith [mul_nonneg h2 (by omega : (0:Int) ≤ dn), mul_nonneg hcd.le (by omega : (0:Int) ≤ dn - dd)]
    have h4 : cn * dd - cd * dn ≥ 0 := by linarith
    nlinarith [mul_nonneg h3 h4]
  · nlinarith [mul_pos hB hE, mul_pos (by omega : (0:Int) < A) hE]
  · have : 0 < A := by omega
    positivity
