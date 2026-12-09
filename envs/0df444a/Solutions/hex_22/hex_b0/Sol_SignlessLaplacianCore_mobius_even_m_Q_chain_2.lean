-- Prove2me | solution 2 for SignlessLaplacianCore.mobius_even_m_Q_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:22:34.916762+00:00
-- url     : https://prove2.me/submissions/71e9b48d-390f-4b95-bb00-83f78a3034b0

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (m : Nat) :
    4 * chebV m ∣ 12 * chebV m := by
  refine ⟨3, ?_⟩
  rw [Nat.mul_comm (4 * chebV m) 3, ← Nat.mul_assoc]
