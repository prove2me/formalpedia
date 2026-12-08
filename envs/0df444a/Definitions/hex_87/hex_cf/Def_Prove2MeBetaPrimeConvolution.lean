-- Prove2me | Definitions.hex_87.hex_cf.Def_Prove2MeBetaPrimeConvolution
-- name    : Prove2MeBetaPrimeConvolution
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:50:07.781779+00:00
-- url     : https://prove2.me/theorems/87cf297f-7e7f-5080-9879-1e358dcf240e
-- title:
--   Ferreira–Simon beta-prime self-convolution identity — definitions
-- statement:
--   The beta and beta-prime laws are measures with the respective Gamma-normalized densities on (0,1) and (0,∞) and zero density elsewhere.
-- source:
--   Rui A. C. Ferreira and Thomas Simon, Convolution of beta prime distribution, Conjecture 1, arXiv:2108.09244v2, https://arxiv.org/pdf/2108.09244v2

import Mathlib

namespace Prove2MeBetaPrimeConvolution

noncomputable def gammaRatio (a b : ℝ) : ℝ :=
  Real.Gamma (a+b) / (Real.Gamma a * Real.Gamma b)

noncomputable def beta (a b : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x =>
    ENNReal.ofReal (if 0 < x ∧ x < 1 then gammaRatio a b * x^(a-1) * (1-x)^(b-1) else 0))

noncomputable def betaPrime (a b : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity (fun x =>
    ENNReal.ofReal (if 0 < x then gammaRatio a b * x^(a-1) / (1+x)^(a+b) else 0))

end Prove2MeBetaPrimeConvolution


