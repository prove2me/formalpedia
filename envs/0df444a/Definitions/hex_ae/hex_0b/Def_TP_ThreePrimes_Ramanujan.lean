-- Prove2me | Definitions.hex_ae.hex_0b.Def_TP_ThreePrimes_Ramanujan
-- name    : TP_ThreePrimes_Ramanujan
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:13:05.682349+00:00
-- url     : https://prove2.me/theorems/ae0bd079-8cce-5532-9a42-90f31190deb9
-- title:
--   The Ramanujan sum
-- statement:
--   `ram q n` is the Ramanujan sum $c_q(n) = \sum_{0 \le b < q,\ (b, q) = 1} e(nb/q)$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/Ramanujan.lean

import Mathlib
import Definitions.hex_be.hex_44.Def_TP_ThreePrimes_CircleMethod

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ThreePrimes

/-- The Ramanujan sum `c_q(n) = ∑_{b < q, (b, q) = 1} e(nb/q)`. -/
noncomputable def ram (q : ℕ) (n : ℤ) : ℂ :=
  ∑ b ∈ (range q).filter (fun b ↦ Nat.Coprime b q), e (n * b / q)

end ThreePrimes


