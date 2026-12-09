-- Prove2me | solution 1 for IntRootFindingCore.evalPoly_sub_divisible
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:53:04.1527+00:00
-- url     : https://prove2.me/submissions/ddd450d1-0d08-4f0a-ba68-cd234a0ade57

import Definitions.hex_96.hex_ad.Def_IntRootFindingCore_9PVRQA

open IntRootFindingCore

theorem solution (p : List Int) (x y : Int) :
    ∃ q : Int, evalPoly p x - evalPoly p y = (x - y) * q := by
  induction p with
  | nil =>
    refine ⟨0, ?_⟩
    unfold evalPoly
    exact (Int.mul_zero _).symm
  | cons a rest ih =>
    rcases ih with ⟨q, hq⟩
    -- (a + x * P(x)) - (a + y * P(y)) = x * (P(x) - P(y)) + (x - y) * P(y)
    --                                  = (x - y) * (x * q + P(y))
    refine ⟨x * q + evalPoly rest y, ?_⟩
    change (a + x * evalPoly rest x) - (a + y * evalPoly rest y) =
           (x - y) * (x * q + evalPoly rest y)
    have hstep : (a + x * evalPoly rest x) - (a + y * evalPoly rest y) =
        x * (evalPoly rest x - evalPoly rest y) + (x - y) * evalPoly rest y := by
      rw [Int.mul_sub, Int.sub_mul]
      omega
    rw [hstep, hq, Int.mul_add]
    have hcomm : x * ((x - y) * q) = (x - y) * (x * q) := by
      rw [← Int.mul_assoc, Int.mul_comm x (x - y), Int.mul_assoc]
    rw [hcomm]
