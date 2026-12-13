-- Prove2me | Definitions.hex_b5.hex_bc.Def_EH_SiegelWalfisz
-- name    : EH_SiegelWalfisz
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:08:10.452017+00:00
-- url     : https://prove2.me/theorems/b5bc4056-80e7-59fc-9e3b-6eb36f9c4135
-- title:
--   The Siegel–Walfisz theorem as a statement
-- statement:
--   `SiegelWalfiszStatement`: for every $A > 0$ there is $C > 0$ with $E_\psi(x;q) \le C x/(\log x)^A$ for all real $x > 2$ and all $q \ge 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelWalfisz.lean

import Mathlib
import Definitions.hex_cf.hex_7f.Def_EH_Basic

namespace ElliottHalberstam

/-- The Siegel–Walfisz theorem (a statement; proved in `SiegelTheorem.lean`, `siegelWalfisz`): for every `A > 0` there is `C > 0`
with `E_ψ(x; q) ≤ C x / (log x)^A` for all real `x > 2` and all `q ≥ 1`. -/
def SiegelWalfiszStatement : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q →
    EPsi x q ≤ C * x / Real.log x ^ A

end ElliottHalberstam


