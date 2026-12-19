-- Prove2me | solution 1 for Aird2026.thm_rank_PGL
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:24:57.01572+00:00
-- url     : https://prove2.me/submissions/cb9eeace-4a98-464f-bf91-c52ae26fccc0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
import Theorems.hex_a0.hex_82.Thm_Aird2026_pgl_rank_ge_unit
import Theorems.hex_7e.hex_45.Thm_Aird2026_pgl_rank_ge_two
import Theorems.hex_1b.hex_69.Thm_Aird2026_pgl_rank_ge_delta
import Theorems.hex_02.hex_46.Thm_Aird2026_pgl_rank_le

set_option autoImplicit false
open Matrix
open scoped MatrixGroups

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.grank (Aird2026.PGLnm n m) = max 2 (Aird2026.projUnitRank n m + Aird2026.delta n m) := by
  apply le_antisymm (Aird2026.pgl_rank_le n m hn hm)
  apply max_le (Aird2026.pgl_rank_ge_two n m hn hm)
  by_cases h : n = 2 ∧ 2 ∣ m
  · obtain ⟨rfl, he⟩ := h
    have := Aird2026.pgl_rank_ge_delta m hm he
    simpa [Aird2026.delta, he] using this
  · have := Aird2026.pgl_rank_ge_unit n m hn hm
    simpa [Aird2026.delta, h] using this
