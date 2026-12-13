-- Prove2me | solution 1 for WeakTree3.after_cherry_upper
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @loader3229
-- created : 2026-12-13T08:46:18.872858+00:00
-- url     : https://prove2.me/submissions/c00a6c65-9dc4-4da6-976d-c0c612990d2d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Std
import Definitions.hex_23.hex_7d.Def_WeakTree3_definitions
import Definitions.hex_86.hex_86.Def_WeakTree3_branches
import Theorems.hex_eb.hex_20.Thm_WeakTree3_Native_after_cherry_upper_cert

theorem solution (xs : List WeakTree3.RootedTree)
    (hbad : (WeakTree3.starTree :: WeakTree3.forkTree 1 1 0 :: xs).Pairwise
      (fun s t => ¬ WeakTree3.Embeds s t))
    (hfit : WeakTree3.RowCharging.Fits
      (fun t : WeakTree3.RootedTree => t.vertices.length) 6 xs) :
    6 + xs.length ≤ 37984690765824 := by
  exact WeakTree3.Native.after_cherry_upper_cert xs hbad hfit
