-- Prove2me | solution 1 for IntRootFindingCore.int_root_divides_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:53:20.832186+00:00
-- url     : https://prove2.me/submissions/e17b4621-f530-405c-af33-03d0ea35a25f

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem solution (a0 : Int) (rest : List Int) (r : Int)
    (hroot : evalPoly (a0 :: rest) r = 0) :
    ∃ k : Int, a0 = r * k := by
  unfold evalPoly at hroot
  refine ⟨-evalPoly rest r, ?_⟩
  rw [Int.mul_neg]
  omega
