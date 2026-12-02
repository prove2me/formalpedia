-- Prove2me | Definitions.hex_80.hex_e6.Def_FQFT_proper_time_kernel
-- name    : FQFT_proper_time_kernel
-- status  : Definition
-- author  : @LG
-- created : 2026-12-01T12:58:35.889731+00:00
-- url     : https://prove2.me/theorems/80e6d445-2edc-5334-8a16-c632079b745f
-- title:
--   Euclidean FQFT proper-time propagator kernel
-- statement:
--   This module defines two real-valued functions. For arbitrary real $q$ and $\Lambda$, `regularizedKernel(q, \Lambda)` is $\exp(-q/\Lambda^2)/q$. For arbitrary real $q$, $\Lambda$, and $T$, `truncatedProperTimeKernel(q, \Lambda,T)` is $\Lambda^{-2}\int_1^T \exp(-\tau q/\Lambda^2)\,d\tau$, using the oriented real interval integral. These definitions impose no domain hypotheses: Lean's total real division convention gives zero when a denominator is zero, and the interval integral reverses sign when $T<1$. The theorem targets using these functions add the positivity assumptions needed for the displayed propagator identities.
-- source:
--   J. W. Moffat, “Beyond the Standard Model,” arXiv:hep-ph/9802228v3 (1998), §III, Eq. (98), p. 15: https://arxiv.org/abs/hep-ph/9802228v3

import Mathlib

namespace FQFT

/--
The scalar Euclidean kernel in the FQFT proper-time regularization.
`q` is the positive Euclidean inverse-propagator denominator and `Λ` is the positive
fundamental scale. Inputs outside the intended domain are still accepted by Lean's
real division convention; theorems impose `0 < q` and `0 < Λ`.
-/
noncomputable def regularizedKernel (q Λ : ℝ) : ℝ := Real.exp (-q / Λ ^ 2) / q

/-- The proper-time integral in Eq. (98), truncated at a finite upper endpoint `T`. -/
noncomputable def truncatedProperTimeKernel (q Λ T : ℝ) : ℝ :=
  (1 / Λ ^ 2) * ∫ τ in (1 : ℝ)..T, Real.exp (-τ * (q / Λ ^ 2))

end FQFT


