-- Prove2me | solution 1 for CartesianChebyshevSNFCore.chebU_at_two
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:34:18.043074+00:00
-- url     : https://prove2.me/submissions/475de48c-7f70-4cff-b408-08b720cfa4f8

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution : ∀ k : Nat, chebU k 2 = (k + 1 : Int)
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    have ih1 := solution (k + 1)
    have ih0 := solution k
    change 2 * chebU (k + 1) 2 - chebU k 2 = ((k + 2 : Nat) + 1 : Int)
    rw [ih1, ih0]
    omega
