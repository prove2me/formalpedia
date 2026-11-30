-- Prove2me | solution 1 for PiLp.coe_proj
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T13:16:38.123138+00:00
-- url     : https://prove2.me/submissions/3c80cc2f-d41e-4dca-80da-ce3ead6020af

import Mathlib

open WithLp ENNReal

set_option autoImplicit false

theorem solution (p : ENNReal) {ι : Type*} (𝕜 : Type*) {E : ι → Type*} [Semiring 𝕜]
    [∀ i, NormedAddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] {i : ι} :
    ⇑(PiLp.proj p (𝕜 := 𝕜) E i) = fun x ↦ x i := by
  rfl
