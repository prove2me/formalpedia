-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.mps_col_odd_buffer_fails_separation
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:24:45.325437+00:00
-- url     : https://prove2.me/submissions/82449638-016f-4111-9ca9-58acc4c9a969

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (Lx w : Nat) (hw1 : 1 ≤ w) (hw2 : w + 1 ≤ Lx) :
    let u : Nat × Nat := (w - 1, 1)
    let c : Nat × Nat := (w, 1)
    mpsColIndex u < 2 * w ∧ 2 * w + 1 ≤ mpsColIndex c ∧ ladderAdj Lx u c := by
  unfold mpsColIndex ladderAdj
  omega
