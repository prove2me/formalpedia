-- Prove2me | solution 1 for Romaniv2026ClearRings.oq2_i_to_ii
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T03:58:14.047045+00:00
-- url     : https://prove2.me/submissions/931e0948-cabb-40c3-aad0-bd2ef21e037f

import Definitions.hex_e2.hex_3d.Def_Romaniv2026ClearRings_Defs
import Mathlib
open Romaniv2026ClearRings
open Matrix

theorem solution {R : Type} [Ring R] (h : RightURSROne R) (p q : R) :
    ∃ r : R, IsUnitRegular r ∧ IsUnit (1 + p * (q - r)) := by
  obtain ⟨r, hr, hu⟩ := h (1 + p * q) (-p) 1 q (by noncomm_ring)
  exact ⟨r, hr, by convert hu using 1; noncomm_ring⟩
