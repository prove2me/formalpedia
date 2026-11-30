-- Prove2me | Definitions.hex_aa.hex_4e.Def_LL_AvgWaveCoeff1128_eC
-- name    : LL_AvgWaveCoeff1128_eC
-- status  : Definition
-- author  : @sthubbar
-- created : 2026-11-28T12:43:45.448638+00:00
-- url     : https://prove2.me/theorems/aa4ec194-c65a-5bcd-a1bb-d324f9d9ebd0
-- title:
--   The additive character $e(x)=\exp(2\pi i x)$
-- statement:
--   eC x is the complex number $\exp(2\pi i x)$ for real $x$.

import Mathlib

namespace LL_AvgWaveCoeff1128

noncomputable section

open Real MeasureTheory Polynomial

noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

end

end LL_AvgWaveCoeff1128


