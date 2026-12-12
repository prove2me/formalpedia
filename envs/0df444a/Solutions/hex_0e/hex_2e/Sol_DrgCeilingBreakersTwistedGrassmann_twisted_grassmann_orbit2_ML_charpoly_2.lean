-- Prove2me | solution 2 for DrgCeilingBreakersTwistedGrassmann.twisted_grassmann_orbit2_ML_charpoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:29:23.439983+00:00
-- url     : https://prove2.me/submissions/1137f7f2-f2d1-4903-a853-818fe594a6ff

import Definitions.hex_c7.hex_22.Def_DrgCeilingBreakersTwistedGrassmann_9E5S2S

open DrgCeilingBreakersTwistedGrassmann

theorem solution (q A x : Int) :
    -- M_L = [[-1, q^2*A], [q-1, q^2*A - q - 1]]
    (x - (-1)) * (x - (q * q * A - q - 1)) - (q - 1) * (q * q * A) = twistedGaloisPoly q A x ∧
    -- Exact discriminant factorization Delta(q, e) = q^2 * (q^2*A^2 + 2*(q-2)*A + 1)
    (q * q * A - q - 2) * (q * q * A - q - 2) + 4 * (q * q * q * A - q - 1) =
      q * q * (q * q * A * A + 2 * (q - 2) * A + 1) := by
  unfold twistedGaloisPoly
  constructor <;> grind
