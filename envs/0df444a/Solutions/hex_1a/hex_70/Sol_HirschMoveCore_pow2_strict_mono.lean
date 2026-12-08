-- Prove2me | solution 1 for HirschMoveCore.pow2_strict_mono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T06:21:49.318217+00:00
-- url     : https://prove2.me/submissions/4b7b87a1-700a-42e5-829c-5f275a7443d5

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22
import Theorems.hex_a8.hex_a1.Thm_HirschMoveCore_pow2_pos

open HirschMoveCore

theorem solution {a b : Nat} (h : a < b) : pow2 a < pow2 b := by
  induction b with
  | zero => omega
  | succ b ih =>
    change pow2 a < 2 * pow2 b
    by_cases heq : a = b
    · subst heq; have := pow2_pos a; omega
    · have hlt := ih (by omega)
      have := pow2_pos b
      omega
