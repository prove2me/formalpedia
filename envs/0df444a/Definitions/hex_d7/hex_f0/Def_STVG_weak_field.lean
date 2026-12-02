-- Prove2me | Definitions.hex_d7.hex_f0.Def_STVG_weak_field
-- name    : STVG_weak_field
-- status  : Definition
-- author  : @LG
-- created : 2026-12-01T09:39:32.056259+00:00
-- url     : https://prove2.me/theorems/d7f090e1-96a3-5a97-8683-df011d946465
-- title:
--   STVG weak-field radial definitions
-- statement:
--   This definition file introduces the radial Yukawa profile \(\phi_{\beta,\mu}(r)=-\beta e^{-\mu r}/r\), its one-dimensional radial Helmholtz residual, the signed Eq. (51) acceleration, the Eq. (52) asymptotic coupling, the Eq. (53) phenomenological amplitude, and the Eq. (54) modified acceleration. Each is a total real-valued expression for arbitrary real arguments; the theorem statements separately impose the positive-radius, positive-mass, and nonnegative-square-root-domain assumptions needed for the intended physical regime.
-- source:
--   J. W. Moffat, “Scalar–tensor–vector gravity theory,” JCAP 03 (2006), 004, §3, Eqs. (47)–(54), https://arxiv.org/abs/gr-qc/0506021v7, DOI: 10.1088/1475-7516/2006/03/004.

import Mathlib

namespace STVG

noncomputable section

/-- The static, spherically symmetric Yukawa profile from Moffat (2006), Eq. (49).
The radial coordinate is kept as an argument so the singular point r = 0 is explicit. -/
def yukawaProfile (β μ : ℝ) : ℝ → ℝ := fun r => -β * Real.exp (-μ * r) / r

/-- The radial Helmholtz residual in Moffat (2006), Eq. (48), on the punctured radial domain. -/
def radialHelmholtzResidual (μ : ℝ) (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  deriv (deriv φ) r + (2 / r) * deriv φ r - μ ^ 2 * φ r

/-- The phenomenological weak-field acceleration written in terms of the asymptotic
coupling and Yukawa amplitude, Moffat (2006), Eq. (51). -/
def accelerationEq51 (Ginf M K r₀ r : ℝ) : ℝ :=
  -(Ginf * M) / r ^ 2 + K * Real.exp (-r / r₀) / r ^ 2 * (1 + r / r₀)

/-- The effective gravitational constant at infinity, Moffat (2006), Eq. (52). -/
def effectiveGInfinity (G₀ M₀ M : ℝ) : ℝ :=
  G₀ * (1 + Real.sqrt (M₀ / M))

/-- The phenomenological Yukawa amplitude, Moffat (2006), Eq. (53).
The source explicitly notes that this calibration is phenomenological. -/
def yukawaAmplitude (G₀ M M₀ : ℝ) : ℝ :=
  G₀ * Real.sqrt (M * M₀)

/-- Moffat's reparameterized STVG point-source acceleration, Eq. (54). -/
def modifiedAcceleration (G₀ M M₀ r₀ r : ℝ) : ℝ :=
  -(G₀ * M) / r ^ 2 *
    (1 + Real.sqrt (M₀ / M) *
      (1 - Real.exp (-r / r₀) * (1 + r / r₀)))

end

end STVG


