-- Prove2me | Definitions.hex_51.hex_c1.Def_TP_ThreePrimes_TypeII
-- name    : TP_ThreePrimes_TypeII
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:13:10.008451+00:00
-- url     : https://prove2.me/theorems/51c1c29f-44bc-5613-8b8e-81c37dfcf746
-- title:
--   The inner sum in the type II estimate
-- statement:
--   `innerII α N M₁ M₂ k k'` is $\sum_{M_1 < m \le M_2,\ mk \le N,\ mk' \le N} e\big(m(k - k')\alpha\big)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/TypeII.lean

import Mathlib
import Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
import Definitions.hex_d4.hex_64.Def_EH_SiegelWalfiszReduction
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset Complex ElliottHalberstam

namespace ThreePrimes

/-- The inner sum `∑_{M₁ < m ≤ M₂, mk ≤ N, mk' ≤ N} e(m(k − k')α)`. -/
noncomputable def innerII (α : ℝ) (N M₁ M₂ k k' : ℕ) : ℂ :=
  ∑ m ∈ (Ioc M₁ M₂).filter (fun m ↦ m * k ≤ N ∧ m * k' ≤ N),
    e (m * (α * ((k : ℝ) - k')))

end ThreePrimes


