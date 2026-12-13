-- Prove2me | Definitions.hex_a1.hex_f0.Def_EH_TypeIIEstimate
-- name    : EH_TypeIIEstimate
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T11:43:19.904415+00:00
-- url     : https://prove2.me/theorems/a1f0f8b8-0753-589b-ab1e-a91e1451c35e
-- title:
--   The bound for one dyadic block of the type II sum
-- statement:
--   Defines
--   $$B_{II}(Q, U, V, N) = \big(2 + \log(N+1)\big)\log N\,\Big(14N + \frac{9QN}{\sqrt V} + \frac{8QN}{\sqrt U} + 5Q^2\sqrt N\Big)$$
--   (`typeIIBlockBound`), the bound for one dyadic block of the type II term of Vaughan's identity, summed over primitive characters of modulus up to $Q$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/TypeIIEstimate.lean

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling
import Definitions.hex_7e.hex_84.Def_EH_TypeI

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

/-- The size of one dyadic block of the type II sum, uniformly in the block. -/
noncomputable def typeIIBlockBound (Q U V N : ℕ) : ℝ :=
  (2 + Real.log ((N : ℝ) + 1)) * (Real.log N *
    (14 * N + 9 * Q * N / √(V : ℝ) + 8 * Q * N / √(U : ℝ) + 5 * (Q : ℝ) ^ 2 * √(N : ℝ)))

end ElliottHalberstam


