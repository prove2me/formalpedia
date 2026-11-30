-- Prove2me | solution 1 for P2M_proj_relu__663cbd470f6b
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:21:50.865001+00:00
-- url     : https://prove2.me/submissions/9099f4eb-0367-495d-bcf9-ceaba903992b

import Mathlib
import Definitions.hex_fc.hex_ea.Def_OneMfld_ClassifyInterval

set_option autoImplicit true
open Function
open Set
theorem _root_.solution {x : ℝ} (h : x <= 0) : (relu x).toReal = 0 := by
  have : 0 = max x 0 := right_eq_sup.mpr h
  dsimp [relu]
  rw [←this]
