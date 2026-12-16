-- Prove2me | Definitions.hex_cc.hex_c8.Def_Chemotaxis_Paper2_IntervalSharpSpectralHolderEmbedding
-- name    : Chemotaxis_Paper2_IntervalSharpSpectralHolderEmbedding
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:56:03.159411+00:00
-- url     : https://prove2.me/theorems/ccc89871-012b-5120-9522-5cb129a3a75b
-- title:
--   Spectral weights for spatial Hölder differences
-- statement:
--   For real exponents $\sigma$ and $\theta$, a complex coefficient sequence $a$, and unit-interval Neumann eigenvalues $\lambda_n=(n\pi)^2$, the definitions introduce the squared reciprocal trace weight and the absolute coefficient weight
--   $$
--   \lambda_n^\theta(1+\lambda_n)^{-2\sigma},\qquad \lambda_n^{\theta/2}|a_n|.
--   $$
--   The frequency of the $n$-th mode is $\sqrt{\lambda_n}$, so the absolute weight measures the coefficient with the frequency raised to the spatial Hölder exponent.
--
--   The weights are the two quantities used to relate fractional spectral control to spatial Hölder differences. The definitions themselves assert no summability threshold or embedding.
-- source:
--   Chemotaxis/Paper2/IntervalSharpSpectralHolderEmbedding.lean, lines 19-78, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_23.hex_0f.Def_Chemotaxis_PDE_Interval_FractionalPowerSpace
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.Paper2.IntervalSharpSpectralHolderEmbedding
open Chemotaxis.PDE.FractionalPower
/-- Reciprocal trace for a spatial Hölder exponent `theta`.  Since the
frequency is `sqrt(lambda_n)`, the squared trace weight is
`lambda_n^theta (1 + lambda_n)^(-2 sigma)`. -/
def holderReciprocalFractionalPowerWeight
    (sigma theta : ℝ) (n : ℕ) : ℝ :=
  neumannEigenvalue 1 n ^ theta *
    reciprocalFractionalPowerWeight 1 sigma n
/-- Absolute coefficient weight appropriate for a `theta`-Hölder difference. -/
def holderCoeffNorm (theta : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℝ :=
  neumannEigenvalue 1 n ^ (theta / 2) * ‖a n‖
end Chemotaxis.Paper2.IntervalSharpSpectralHolderEmbedding
end
end


