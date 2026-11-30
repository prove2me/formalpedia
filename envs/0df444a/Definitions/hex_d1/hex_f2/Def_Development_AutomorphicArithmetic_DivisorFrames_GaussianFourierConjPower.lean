-- Prove2me | Definitions.hex_d1.hex_f2.Def_Development_AutomorphicArithmetic_DivisorFrames_GaussianFourierConjPower
-- name    : Development_AutomorphicArithmetic_DivisorFrames_GaussianFourierConjPower
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:11.022094+00:00
-- url     : https://prove2.me/theorems/d1f2c33e-0710-5a78-bedd-5629b455b216
-- title:
--   Gaussian Fourier Conj Power
-- statement:
--   Definitions and structural lemmas for Gaussian Fourier Conj Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/GaussianFourierConjPower.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable def gE (y s : ℂ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * (s * starRingEnd ℂ s) -
    (Real.pi : ℂ) * Complex.I * (s * y + starRingEnd ℂ s * starRingEnd ℂ y))


