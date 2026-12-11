-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.gauss_star_redundancy_plateau
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:25:18.996293+00:00
-- url     : https://prove2.me/submissions/24eadee9-37eb-4e65-b24a-4b9bc3ce7e6b

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (e1 e2 e3 : Bool)
    (hG : Bool.xor (Bool.xor e1 e2) e3 = false) :
    e3 = Bool.xor e1 e2 := by
  cases e1 <;> cases e2 <;> cases e3 <;> simp at hG ⊢
