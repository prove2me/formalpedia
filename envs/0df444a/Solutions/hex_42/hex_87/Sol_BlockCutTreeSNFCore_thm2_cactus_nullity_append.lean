-- Prove2me | solution 1 for BlockCutTreeSNFCore.thm2_cactus_nullity_append
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:47:45.02061+00:00
-- url     : https://prove2.me/submissions/713acfa5-208f-4d87-b923-f6fbad7d702f

import Definitions.hex_95.hex_28.Def_BlockCutTreeSNFCore_8J3RSR

open BlockCutTreeSNFCore

theorem solution (es1 es2 : List Nat) :
    cactusNullity (es1 ++ es2) = cactusNullity es1 + cactusNullity es2 := by
  induction es1 with
  | nil => simp [cactusNullity]
  | cons b tl ih =>
    simp only [List.cons_append, cactusNullity, ih]
    omega
