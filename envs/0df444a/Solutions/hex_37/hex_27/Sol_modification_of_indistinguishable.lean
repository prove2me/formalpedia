-- Prove2me | solution 1 for modification_of_indistinguishable
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-11-28T12:58:19.915259+00:00
-- url     : https://prove2.me/submissions/aa6e5a45-1eb1-429a-a126-b8865afb8ca3

import Mathlib

open MeasureTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : T → Ω → E}

set_option autoImplicit false

theorem solution (h : ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω) :
    ∀ t, X t =ᵐ[P] Y t := by
  intro t
  filter_upwards [h] with ω hω
  exact hω t
