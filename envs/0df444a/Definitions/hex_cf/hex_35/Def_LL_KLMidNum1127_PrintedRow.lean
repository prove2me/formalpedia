-- Prove2me | Definitions.hex_cf.hex_35.Def_LL_KLMidNum1127_PrintedRow
-- name    : LL_KLMidNum1127_PrintedRow
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-27T22:38:35.6935+00:00
-- url     : https://prove2.me/theorems/cf35fc05-e8f1-4788-b703-27c3e880492d
-- title:
--   A printed row of Kadiri and Lumley's Table 2
-- statement:
--   A row of Table 2 stored as seven natural numbers: the log index $k$, so that $x_0=e^k$, or $x_0=4\cdot10^{18}$ when $k=0$; the weight exponent $m$; $\delta$ in units of $10^{-12}$; the height; $\sigma$ in hundredths; $a$ in units of $10^{-4}$; and the gap denominator $\Delta$.

import Mathlib

namespace LL_KLMidNum1127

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

end LL_KLMidNum1127


