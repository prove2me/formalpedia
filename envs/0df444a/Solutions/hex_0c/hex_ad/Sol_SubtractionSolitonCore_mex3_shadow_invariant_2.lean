-- Prove2me | solution 2 for SubtractionSolitonCore.mex3_shadow_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:52:33.052985+00:00
-- url     : https://prove2.me/submissions/51f06cfa-5981-4c0d-bab0-1183b92cd6a6

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78

open SubtractionSolitonCore

theorem solution (a b w : Nat) (h : w ≠ mex2 a b) :
    mex3 a b w = mex2 a b := by
  unfold mex2 mex3 at *
  split at h
  · split
    · rfl
    · omega
  · split
    · omega
    · split at h
      · split
        · rfl
        · omega
      · split
        · omega
        · split
          · rfl
          · omega
