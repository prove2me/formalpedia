-- Prove2me | Definitions.hex_cf.hex_fe.Def_MaynardLemma6Fourier
-- name    : MaynardLemma6Fourier
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T13:40:56.389038+00:00
-- url     : https://prove2.me/theorems/cffe429d-ef17-5ef0-b813-b7b2ac19c12a
-- title:
--   Fourier–Laplace transforms for Maynard (6.15)
-- statement:
--   For $f:\mathbb R\to\mathbb C$, these definitions set
--
--   $$F_f(t)=\int_{\mathbb R}e^{-(1+i\xi)t}f(\xi)\,d\xi,
--    \qquad \operatorname{pair}(\xi,\eta)=2+i(\xi+\eta).$$
--
--   They fix the damped inverse Fourier normalization and the two-frequency denominator used in Maynard's equations (6.6) and (6.15), without inserting a factor of $2\pi$. The declarations are purely definitional and assert no analytic identities.
-- source:
--   James Maynard, Large gaps between primes, https://arxiv.org/pdf/1408.5110v2, equations (6.5)–(6.6), p. 9, and the kernel of (6.15), p. 10.

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false

namespace MaynardLemma6

open scoped ComplexConjugate
open MeasureTheory Set

/-- The frequency multiplier in the kernel of (6.15). -/
noncomputable def frequency (ξ : ℝ) : ℂ := 1 + Complex.I * (ξ : ℂ)

/-- The damped inverse Fourier transform, written without a `2π` factor as in
Maynard's (6.6). -/
noncomputable def fourierLaplace (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ ξ : ℝ, Complex.exp (-(frequency ξ) * (t : ℂ)) * f ξ


/-- The denominator in the two-frequency kernel of (6.15). -/
noncomputable def pairFrequency (ξ η : ℝ) : ℂ :=
  2 + Complex.I * ((ξ + η : ℝ) : ℂ)


end MaynardLemma6


