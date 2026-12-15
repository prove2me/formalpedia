-- Prove2me | solution 1 for Erdos128.Slab.outer_isInducedC5
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:48:29.395588+00:00
-- url     : https://prove2.me/submissions/cd08affa-a06d-4f48-9745-3f0ac91a0d17

import Mathlib
import Definitions.hex_94.hex_15.Def_E128_Grotzsch

open Erdos128
open Erdos128.Slab
open Finset
theorem solution : IsInducedC5 grotzsch outer where
  inj := Fin.castLE_injective (by norm_num)
  adj := by decide
