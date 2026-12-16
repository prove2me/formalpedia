-- Prove2me | Definitions.hex_c8.hex_61.Def_Chemotaxis_Paper2_IntervalSharpSpectralPhysicalFractionalDivergenceL2
-- name    : Chemotaxis_Paper2_IntervalSharpSpectralPhysicalFractionalDivergenceL2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:29:00.489467+00:00
-- url     : https://prove2.me/theorems/c8619ffc-341f-54a1-b1ac-a25b8a9b541c
-- title:
--   Real Sine Amplitudes for Fractional Divergence on the Unit Interval
-- statement:
--   On $(0,1)$, let $\Delta_N$ be the Laplacian with homogeneous Neumann boundary conditions at both endpoints. The eigenvalues of $-\Delta_N$ are $\lambda_n=n^2\pi^2$ for $n=0,1,2,\ldots$, with first nonzero eigenvalue $\pi^2$. For any $\omega,\sigma,t\in\mathbb{R}$, any real sequence $(a_n)_{n\geq 0}$, and each $n\geq 0$, define the real sine amplitude by
--   $$
--   A_n=(1+\lambda_n)^\sigma\sqrt{\lambda_n}\,e^{-t(\lambda_n+\omega)}a_n.
--   $$
--
--   This definition gives the modewise coefficient for $(1-\Delta)^\sigma\operatorname{div}e^{-t(\omega-\Delta_N)}$ in the sine representation. The divergence contributes the factor $\sqrt{\lambda_n}$, the fractional power uses the unit shift, and the exponential uses the shift $\omega$.
-- source:
--   Chemotaxis/Paper2/IntervalSharpSpectralPhysicalFractionalDivergenceL2.lean, lines 28-35, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5b.hex_f5.Def_Chemotaxis_PDE_Interval_ResolventEstimate
import Mathlib

set_option maxSynthPendingDepth 3

section
open MeasureTheory
noncomputable section
namespace Chemotaxis.Paper2.IntervalSharpSpectralPhysicalFractionalDivergenceL2
open Chemotaxis.PDE.ResolventEstimate
/-- Real sine amplitude of
`(1 - Delta)^sigma div exp(-t(omega - Delta_N))`. -/
def intervalShiftOneFractionalDivergenceAmp
    (omega sigma t : ℝ) (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  shiftedNeumannEigenvalue 1 n ^ sigma *
    Chemotaxis.Paper3.unitIntervalNeumannSpectrum.eigenvalue n ^
      (1 / 2 : ℝ) *
    Real.exp (-(shiftedNeumannEigenvalue omega n * t)) * a n
end Chemotaxis.Paper2.IntervalSharpSpectralPhysicalFractionalDivergenceL2
end
end


