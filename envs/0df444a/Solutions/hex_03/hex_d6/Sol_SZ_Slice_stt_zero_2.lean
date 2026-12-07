-- Prove2me | solution 2 for SZ.Slice.stt_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:43:31.934495+00:00
-- url     : https://prove2.me/submissions/f570b3b3-e60a-4a02-810f-4cea785e8327

import Definitions.hex_d1.hex_28.Def_SZ_Slice
import Mathlib.Tactic.Push
import Definitions.hex_e1.hex_8a.Def_SZ_SliceHygiene
set_option autoImplicit false
open SZ
open SZ.Slice
variable {S : Slice}
theorem solution (S : Slice) (j k₀ : ℤ) :
    stt S j k₀ 0 = (-S.p * j * (S.m : ℤ), (S.p * k₀ + 1) * (S.m : ℤ)) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
