-- Prove2me | Definitions.hex_9e.hex_f0.Def_EH_UnsmoothedSums
-- name    : EH_UnsmoothedSums
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:27:04.735826+00:00
-- url     : https://prove2.me/theorems/9ef0f992-6af3-5749-a2ea-6818ad26e513
-- title:
--   Smoothed sums with the weight 1 − n/y
-- statement:
--   For $b : \mathbb{N} \to \mathbb{C}$ and $y > 0$ defines
--   $$S_b(y) = \sum_{1 \le n \le y} b(n)\Big(1 - \frac ny\Big)$$
--   (`smoothSum`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/UnsmoothedSums.lean

import Mathlib
import Definitions.hex_f8.hex_a4.Def_EH_SmoothedSums

open Finset

open scoped ArithmeticFunction.vonMangoldt

namespace ElliottHalberstam

/-- The smoothed sum `∑_{n ≤ y} bₙ (1 − n/y)`. -/
noncomputable def smoothSum (b : ℕ → ℂ) (y : ℝ) : ℂ :=
  ∑ n ∈ Ioc 0 ⌊y⌋₊, b n * ((1 - n / y : ℝ) : ℂ)

end ElliottHalberstam


