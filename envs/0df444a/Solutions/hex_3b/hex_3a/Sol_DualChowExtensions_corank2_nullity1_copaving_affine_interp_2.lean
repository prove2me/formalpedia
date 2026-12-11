-- Prove2me | solution 2 for DualChowExtensions.corank2_nullity1_copaving_affine_interp
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T16:15:45.096556+00:00
-- url     : https://prove2.me/submissions/37b715e4-9a04-4007-aa5b-d311a3641ca7

import Definitions.hex_1d.hex_a2.Def_DualChowExtensionsSharp_915APP

open DualChowExtensions

theorem solution (P Q Ar xH n r : Int)
    (h0 : 0 * P + Q = xH) (h1 : 1 * P + Q = Ar) :
    (n - r + 1) * P + Q = (n - r + 1) * Ar - (n - r) * xH := by
  have hQ : Q = xH := by rw [Int.zero_mul, Int.zero_add] at h0; exact h0
  have hP : P = Ar - xH := by rw [Int.one_mul, hQ] at h1; omega
  rw [hP, hQ, Int.mul_sub]
  have hstep : (n - r + 1) * xH = (n - r) * xH + xH := by
    rw [Int.add_mul, Int.one_mul]
  omega
