-- Prove2me | solution 1 for LiebMarcus.thm_hermite_bombieri_monotone
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:47:11.828463+00:00
-- url     : https://prove2.me/submissions/fb94e515-887a-40ae-9738-3db6a9f82e5b

import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (d s k : Nat)
    (hs : 1 ≤ s) (hk : 2 * k ≤ d) :
    2 * k < 2 * d + s - 2 * k := by
  omega
