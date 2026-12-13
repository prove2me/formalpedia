-- Prove2me | Definitions.hex_0b.hex_60.Def_LL_KLEndpoint92_PrintedRow
-- name    : LL_KLEndpoint92_PrintedRow
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-12-13T11:35:56.116505+00:00
-- url     : https://prove2.me/theorems/0b60cc2e-3d2d-5a6e-b054-42ac5aa6caaf
-- title:
--   A row of Table 2
-- statement:
--   A record of seven natural numbers: log index, $m$, $\delta$ in units of $10^{-12}$, height, $\sigma$ in hundredths, $a$ in units of $10^{-4}$, and the gap denominator $\Delta$.

import Mathlib

namespace LL_KLEndpoint92

noncomputable section

open Real

structure PrintedRow where
  logIndex : ℕ
  m : ℕ
  deltaUnits : ℕ
  height : ℕ
  sigmaUnits : ℕ
  aUnits : ℕ
  gapDenom : ℕ
  deriving DecidableEq, Repr

end

end LL_KLEndpoint92


