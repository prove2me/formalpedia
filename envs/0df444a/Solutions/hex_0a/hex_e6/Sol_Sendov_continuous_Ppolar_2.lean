-- Prove2me | solution 2 for Sendov.continuous_Ppolar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:21:08.244489+00:00
-- url     : https://prove2.me/submissions/d5722174-1982-496e-bb64-e7b774c9e415

import Definitions.hex_3b.hex_42.Def_Sendov_Common_Chord
import Definitions.hex_f4.hex_47.Def_Sendov_Reduction_Setup
set_option autoImplicit false
open Sendov
variable {n : ℕ} {a x t α : ℝ}
theorem solution (a x : ℝ) : Continuous fun t : ℝ => Ppolar a x t := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Ppolar; first | fun_prop | continuity | measurability | simp_all | aesop)
