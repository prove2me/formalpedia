-- Prove2me | Definitions.hex_68.hex_6b.Def_TP_ThreePrimes_CircleShift
-- name    : TP_ThreePrimes_CircleShift
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:14:04.07803+00:00
-- url     : https://prove2.me/theorems/686b1306-6822-5282-a1c3-86974c0445fe
-- title:
--   The number of compositions of N into three parts
-- statement:
--   `K3 N` is $K_3(N) = \#\{(a, b, c) \in [1, N]^3 : a + b + c = N\}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/CircleShift.lean

import Mathlib
import Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs

open Finset ArithmeticFunction ElliottHalberstam

namespace ThreePrimes

/-- `K₃(N) = #{(a, b, c) ∈ [1, N]³ : a + b + c = N}`. -/
noncomputable def K3 (N : ℕ) : ℝ :=
  ∑ a ∈ Ioc 0 N, ∑ b ∈ Ioc 0 N, ∑ c ∈ Ioc 0 N, if a + b + c = N then (1 : ℝ) else 0

end ThreePrimes


