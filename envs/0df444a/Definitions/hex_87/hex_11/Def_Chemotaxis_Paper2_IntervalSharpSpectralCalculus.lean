-- Prove2me | Definitions.hex_87.hex_11.Def_Chemotaxis_Paper2_IntervalSharpSpectralCalculus
-- name    : Chemotaxis_Paper2_IntervalSharpSpectralCalculus
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:35:23.303231+00:00
-- url     : https://prove2.me/theorems/87116933-0dc2-52f9-9273-26f00ad50f01
-- title:
--   Shifted Neumann fractional spectral calculus
-- statement:
--   For real $\omega,\sigma,t$ and a complex coefficient sequence $a=(a_n)_{n\ge0}$, let $A_\omega=-\Delta_N+\omega$ on the unit interval, with homogeneous Neumann boundary conditions, and let $\lambda_n=(n\pi)^2$. The definitions give the coefficient action of the fractional power, its coefficient energy and norm, and the coefficient action of the heat difference.
--   $$
--   b_n=(\omega+\lambda_n)^\sigma a_n,\qquad E=\sum_{n\ge0}|b_n|^2,\qquad N=\sqrt E,\qquad d_n=\bigl(e^{-t(\omega+\lambda_n)}-1\bigr)a_n.
--   $$
--   For $\omega=1$, the squared norm has weight $(1+\lambda_n)^{2\sigma}$ on $|a_n|^2$.
--
--   These definitions specify the fractional regularity quantities and the heat increment directly in Neumann coefficient coordinates.
-- source:
--   Chemotaxis/Paper2/IntervalSharpSpectralCalculus.lean, lines 34-445, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_b0.Def_Chemotaxis_PDE_Interval_AnalyticSemigroupGen
import Mathlib

set_option maxSynthPendingDepth 3

section
noncomputable section
namespace Chemotaxis.Paper2.IntervalSharpSpectralCalculus
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.PDE.AnalyticSemigroupGen
/-- Coefficient action of `(-Delta_N + omega)^sigma`. -/
def shiftedSpectralFractionalCoeff
    (omega sigma : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  ((shiftedNeumannEigenvalue omega n) ^ sigma : ℝ) * a n
/-- Genuine shifted spectral fractional energy. -/
def shiftedSpectralFractionalEnergy
    (omega sigma : ℝ) (a : ℕ → ℂ) : ℝ :=
  coeffL2Energy (shiftedSpectralFractionalCoeff omega sigma a)
/-- Genuine shifted spectral fractional norm.  For `omega = 1`, its square is
`sum_n (1 + (n*pi)^2)^(2*sigma) * |a_n|^2`. -/
def shiftedSpectralFractionalNorm
    (omega sigma : ℝ) (a : ℕ → ℂ) : ℝ :=
  coeffL2Norm (shiftedSpectralFractionalCoeff omega sigma a)
/-- Coefficients of `(exp (-t A_omega) - I)a`. -/
def shiftedNeumannHeatDifferenceCoeff
    (omega t : ℝ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  shiftedNeumannHeatCoeff omega t a n - a n
end Chemotaxis.Paper2.IntervalSharpSpectralCalculus
end
end


