-- Prove2me | solution 3 for SZ.Slice.stt_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:04:33.77149+00:00
-- url     : https://prove2.me/submissions/0a3a778e-ba5d-4cb7-8528-f16276349514

import Definitions.hex_d1.hex_28.Def_SZ_Slice
import Mathlib.Tactic.Push
import Definitions.hex_e1.hex_8a.Def_SZ_SliceHygiene
set_option autoImplicit false
open SZ
open SZ.Slice
variable {S : Slice}
theorem solution (S : Slice) (j k₀ : ℤ) (k : ℕ) :
    stt S j k₀ (k + 1) = ((S.m : ℤ) * ((stt S j k₀ k).1 - S.dA (S.w0 j k₀) k),
      (S.m : ℤ) * ((stt S j k₀ k).2 - S.dB (S.w0 j k₀) k)) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold stt; try unfold S.dB; try unfold S.w0; first | rfl | omega | ring | norm_num | simp_all | grind)
