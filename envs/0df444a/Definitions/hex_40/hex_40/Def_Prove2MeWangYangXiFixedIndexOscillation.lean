-- Prove2me | Definitions.hex_40.hex_40.Def_Prove2MeWangYangXiFixedIndexOscillation
-- name    : Prove2MeWangYangXiFixedIndexOscillation
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:24:52.660259+00:00
-- url     : https://prove2.me/theorems/404079cf-a08a-599f-a37f-5965499661ad
-- title:
--   Both strict signs occur infinitely often in the fixed-index Xi differences — definitions
-- statement:
--   The local completed Xi germ at one half uses the original zeta, gamma, and pi factors. The even derivative, factorials, and factor 8·4^n give the stated real coefficients. Apply the forward difference r times and multiply by (−1)^r.
-- source:
--   Larry X. W. Wang and Neil N. Y. Yang, author manuscript, Conjecture 1.10 and equation (1), https://cfc.nankai.edu.cn/_upload/article/files/81/18/f83d37e449ebaf1b2f4141fa59be/9323c2fc-4d6a-4610-a747-1bd985a7be41.pdf

import Mathlib

namespace Prove2MeWangYangXiFixedIndexOscillation

noncomputable def xiGerm (s : ℂ) : ℂ :=
  (1/2 : ℂ)*s*(s-1)*(Real.pi : ℂ)^(-s/2)*Complex.Gamma (s/2)*riemannZeta s

noncomputable def coefficient (n : ℕ) : ℝ :=
  (iteratedDeriv (2*n) xiGerm (1/2 : ℂ)).re*(n.factorial : ℝ)/
    (8*(4 : ℝ)^n*((2*n).factorial : ℝ))

def forward (a : ℕ → ℝ) (n : ℕ) : ℝ := a (n+1)-a n

noncomputable def signedDifference (n r : ℕ) : ℝ :=
  (-1 : ℝ)^r*((forward^[r]) coefficient) n

end Prove2MeWangYangXiFixedIndexOscillation


