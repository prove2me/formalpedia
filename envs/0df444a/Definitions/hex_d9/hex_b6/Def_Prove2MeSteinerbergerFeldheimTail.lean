-- Prove2me | Definitions.hex_d9.hex_b6.Def_Prove2MeSteinerbergerFeldheimTail
-- name    : Prove2MeSteinerbergerFeldheimTail
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:29:58.174763+00:00
-- url     : https://prove2.me/theorems/d9b69c5d-0e37-56a5-a4dc-b3b4db54b1d7
-- title:
--   One distribution refutes both quantitative Feldheim tail bounds — definitions
-- statement:
--   The explicit density is the negative derivative of the survival function on the nonnegative line. The two independent copies use the product measure. The events both require the sum to be at least twice the threshold, and differ by the two closed comparisons of the minimum with that threshold.
-- source:
--   Steinerberger, A Sharp Estimate for Probability Distributions, §1.3; also Some Open Problems §24, Questions 1 and 2, https://arxiv.org/pdf/1801.00663v3#page=3

import Mathlib

namespace Prove2MeSteinerbergerFeldheimTail

open MeasureTheory

noncomputable def density (x : ℝ) : ℝ :=
  if 0 ≤ x then (1+x/100)*Real.exp (-x-x^2/200) else 0

noncomputable def law : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (density x))

noncomputable def mean : ℝ :=
  ∫ x : ℝ, x ∂law

noncomputable def numerator (z : ℝ) : ℝ :=
  ((law.prod law) {p : ℝ×ℝ | 2*z ≤ p.1+p.2 ∧ min p.1 p.2 ≤ z}).toReal

noncomputable def denominator (z : ℝ) : ℝ :=
  ((law.prod law) {p : ℝ×ℝ | 2*z ≤ p.1+p.2 ∧ z ≤ min p.1 p.2}).toReal

noncomputable def ratio (z : ℝ) : ℝ :=
  numerator z/denominator z

end Prove2MeSteinerbergerFeldheimTail


