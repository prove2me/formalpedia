-- Prove2me | solution 1 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.CS.im_conj_mul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:18:16.269491+00:00
-- url     : https://prove2.me/submissions/ee13a344-88fb-46e1-9eaa-85a2269adc9d

import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution (δ a b : ℂ) :
    (starRingEnd ℂ (δ * a) * (δ * b)).im =
      Complex.normSq δ * (starRingEnd ℂ a * b).im := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  ring
