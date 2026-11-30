-- Prove2me | solution 1 for WeakCouplingHawkingPage.unstable_stationary_point_is_critical
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-27T09:20:58.806316+00:00
-- url     : https://prove2.me/submissions/7a0076d4-ccaa-4b27-a4f9-9700e554b52d

import Mathlib
import Definitions.hex_a2.hex_d7.Def_WeakCouplingLandauPolynomial
theorem solution (alpha b u : ℝ)
    (hb : b < 0) (hu : 0 < u) (hu_half : u < 1 / 2)
    (hstationary : alpha = -2 * b * u ^ 2) :
    2 * alpha * u + 4 * b * u ^ 3 = 0 ∧
      2 * alpha + 12 * b * u ^ 2 < 0 := by
  subst hstationary
  have h2 : 0 < u ^ 2 := by positivity
  refine ⟨by ring, ?_⟩
  nlinarith


