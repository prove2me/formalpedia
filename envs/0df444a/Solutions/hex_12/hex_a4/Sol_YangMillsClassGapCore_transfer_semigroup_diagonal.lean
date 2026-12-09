-- Prove2me | solution 1 for YangMillsClassGapCore.transfer_semigroup_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:33:32.836826+00:00
-- url     : https://prove2.me/submissions/653bcb16-aeaa-4f18-b081-de839035bd8a

import Definitions.hex_b1.hex_61.Def_YangMillsClassGapCore_8BM80S

open YangMillsClassGapCore

theorem solution (n : Nat) (μ f : Fin n → Int) (a b : Nat) :
    ∀ i : Fin n, μ i ^ a * (μ i ^ b * f i) = μ i ^ (a + b) * f i := by
  intro i
  rw [← Int.mul_assoc, ← Int.pow_add]
