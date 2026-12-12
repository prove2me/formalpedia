-- Prove2me | solution 1 for DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_orbit2_ML_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:28:39.526215+00:00
-- url     : https://prove2.me/submissions/da17d157-3f9f-41cd-b50c-acc952b85563

import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution (q A x : Int) :
    -- M_L = [[-1, q^2*A], [q-1, q^2*A - q - 1]]
    (x - (-1)) * (x - (q * q * A - q - 1)) - (q - 1) * (q * q * A) = twistedGaloisPoly q A x ∧
    -- Exact discriminant factorization Delta(q, e) = q^2 * (q^2*A^2 + 2*(q-2)*A + 1)
    (q * q * A - q - 2) * (q * q * A - q - 2) + 4 * (q * q * q * A - q - 1) =
      q * q * (q * q * A * A + 2 * (q - 2) * A + 1) := by
  simp only [bsmDiffNum, bsmExcNum, parabolaMarginNum, twistedGaloisPoly]
  repeat' apply And.intro
  all_goals first | ring | norm_num | decide
