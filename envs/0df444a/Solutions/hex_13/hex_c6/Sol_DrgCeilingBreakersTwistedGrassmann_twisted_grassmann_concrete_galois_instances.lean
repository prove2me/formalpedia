-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_concrete_galois_instances
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:29:51.556325+00:00
-- url     : https://prove2.me/submissions/9af1a14c-5434-4a9d-967c-2bb2917bf267

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution :
    -- (2, 2): A=3, P = x^2 - 8x - 21, Delta = 4*37, x_+ in (10.082, 10.083)
    twistedGaloisPoly 2 3 10 = -1 ∧
    twistedGaloisPoly 2 3 11 = 12 ∧
    (37 * 3000 * 3000 > 18248 * 18248 ∧ 37 * 3000 * 3000 < 18251 * 18251) ∧
    -- (3, 2): A=4, P = x^2 - 31x - 104, Delta = 9*153, x_+ in (34.053, 34.055)
    twistedGaloisPoly 3 4 34 = -2 ∧
    twistedGaloisPoly 3 4 35 = 36 ∧
    (153 * 1000 * 1000 > 12369 * 12369 ∧ 153 * 1000 * 1000 < 12370 * 12370) ∧
    -- (2, 3): A=7, P = x^2 - 24x - 53, Delta = 4*197, x_+ in (26.035, 26.036)
    twistedGaloisPoly 2 7 26 = -1 ∧
    twistedGaloisPoly 2 7 27 = 28 ∧
    (197 * 1000 * 1000 > 14035 * 14035 ∧ 197 * 1000 * 1000 < 14036 * 14036) := by
  try simp only [bsmDiffNum, bsmExcNum, parabolaMarginNum, twistedGaloisPoly]
  repeat' apply And.intro
  all_goals first | (norm_num; done) | ring
