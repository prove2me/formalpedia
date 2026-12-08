-- Prove2me | solution 2 for Formalism.L2.Ker.Cd.IntegralLatticeDensity.CS.im_conj_mul
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:19:32.505536+00:00
-- url     : https://prove2.me/submissions/455f96c8-e8b7-4e3f-b1ba-a4dd58ef1992

import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring

set_option autoImplicit false

theorem solution (δ a b : ℂ) :
    (starRingEnd ℂ (δ * a) * (δ * b)).im =
      Complex.normSq δ * (starRingEnd ℂ a * b).im := by
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  ring
