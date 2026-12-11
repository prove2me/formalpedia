-- Prove2me | solution 1 for HeisenbergSU3Chasms.heisenberg_prime_S_minus_rayleigh
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:03:52.31273+00:00
-- url     : https://prove2.me/submissions/53c48ba1-059f-4c16-a19c-321b6291080d

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms
theorem solution (p : Rat) :
    (p + 2) / 2 - 2 * (p - 1) = -3 * (p - 2) / 2 := by
  first
    | (intros; grind)
    | grind
    | (intros; simp only []; grind)
    | (intro p q disc lam; subst_vars; grind)
    | (simp only []; decide)
