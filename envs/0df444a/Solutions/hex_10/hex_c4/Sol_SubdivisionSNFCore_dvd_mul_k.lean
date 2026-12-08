-- Prove2me | solution 1 for SubdivisionSNFCore.dvd_mul_k
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:20:37.95927+00:00
-- url     : https://prove2.me/submissions/5feac95d-955a-4275-b0b9-3310b0c25bfe

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (a b k : Int) (h : a ∣ b) : k * a ∣ k * b := by
  rcases h with ⟨q, hq⟩
  exact ⟨q, by rw [hq, Int.mul_assoc]⟩
