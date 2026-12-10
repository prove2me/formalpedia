-- Prove2me | solution 2 for GlobalTheory.ConjHalfCocycle.comm4
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T16:56:02.049175+00:00
-- url     : https://prove2.me/submissions/9b53918c-407b-4dc6-806b-9f4c0b170ccd

import Mathlib
set_option autoImplicit false
noncomputable section
theorem solution {R : Type} [CommRing R] (c a h H : R) : c * (a * h * H) = c * a * H * h := by ring
