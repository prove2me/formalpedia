-- Prove2me | solution 2 for SinkhornTropicalCore.fiedler_antisymmetric_cancellation
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:12:05.045203+00:00
-- url     : https://prove2.me/submissions/c97d83b9-0fbc-475f-95ee-5c35ccbc594f

import Mathlib
set_option autoImplicit false

theorem solution (v1 vn δ normSq n : Int) (hanti : vn = -v1) :
    δ * (v1 * v1 - vn * vn) = 0 ∧
    (normSq + n * δ * (v1 * v1 - vn * vn) - n * (δ * (v1 - vn)) * (δ * (v1 - vn)) =
      normSq - 4 * n * (δ * δ) * (v1 * v1)) := by
  subst hanti
  constructor <;> ring
