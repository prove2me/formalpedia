-- Prove2me | solution 1 for GlobalTheory.LinExactAt.idem_calc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T22:20:17.226414+00:00
-- url     : https://prove2.me/submissions/004178cd-7853-4305-b10c-9e54a41b8d81

import Mathlib
set_option autoImplicit false

theorem solution {R : Type} [CommRing R] (E C s t : R) (he : E * E = E) (hcc : C * C = C) (hc : E * C = 0)
    (hs : E * s = s) (hcs : C * t = t) : (1 - E + s) * (1 - C + t) * (1 - (E + C)) = 1 - (E + C) := by
  have h1 : s * E = s := by rw [mul_comm]; exact hs
  have h2 : t * C = t := by rw [mul_comm]; exact hcs
  have h3 : C * E = 0 := by rw [mul_comm]; exact hc
  have hsC : s * C = 0 := by rw [← h1, mul_assoc, hc, mul_zero]
  have htE : t * E = 0 := by rw [← h2, mul_assoc, h3, mul_zero]
  have k1 : (1 - C + t) * (1 - (E + C)) = 1 - (E + C) := by
    linear_combination hcc + h3 - htE - h2
  have k2 : (1 - E + s) * (1 - (E + C)) = 1 - (E + C) := by
    linear_combination he + hc - h1 - hsC
  rw [mul_assoc, k1, k2]
