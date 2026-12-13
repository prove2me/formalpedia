-- Prove2me | Definitions.hex_fc.hex_25.Def_TP_ThreePrimes_ZetaLogSeries
-- name    : TP_ThreePrimes_ZetaLogSeries
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:12:46.015912+00:00
-- url     : https://prove2.me/theorems/fc25693b-8a8d-5172-88a9-871a92e85d8d
-- title:
--   An antiderivative of (log u)^j u^(-s)
-- statement:
--   `logPrim s j u` is defined by $F_0(u) = u^{1-s}/(1 - s)$ and $F_{j+1}(u) = (\log u)^{j+1}u^{1-s}/(1 - s) - \frac{j + 1}{1 - s}F_j(u)$, so that $F_j'(u) = (\log u)^j u^{-s}$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/ZetaLogSeries.lean

import Mathlib
import Definitions.hex_e7.hex_cd.Def_EH_LFunctionLowerBounds

open Finset Filter Topology

namespace ThreePrimes

open ElliottHalberstam

/-- An antiderivative of `(log u)^j u^{-s}`. -/
noncomputable def logPrim (s : ℂ) : ℕ → ℝ → ℂ
  | 0, u => (u : ℂ) ^ (1 - s) / (1 - s)
  | j + 1, u => ((Real.log u : ℝ) : ℂ) ^ (j + 1) * (u : ℂ) ^ (1 - s) / (1 - s) -
      ((j + 1 : ℕ) : ℂ) / (1 - s) * logPrim s j u

end ThreePrimes


