-- Prove2me | Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds
-- name    : TP_ThreePrimes_PsiBounds
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:14:04.113636+00:00
-- url     : https://prove2.me/theorems/c5566dd4-9056-5639-ba17-409b6b4d778a
-- title:
--   The prime number theorem with error term (statement)
-- statement:
--   `PNTStatement`: for every $A > 0$ there is $C > 0$ with $|\psi(x) - x| \le C x/(\log x)^A$ for all real $x > 2$, where $\psi$ is Chebyshev's function.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/PsiBounds.lean

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem
import Definitions.hex_15.hex_b0.Def_TP_ThreePrimes_MajorArcs

open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius

namespace ThreePrimes

/-- **The prime number theorem with an error term**: `ψ(x) = x + O(x/(log x)^A)` for every
`A > 0`. -/
def PNTStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → |Chebyshev.psi x - x| ≤ C * x / Real.log x ^ A

end ThreePrimes


