-- Prove2me | solution 1 for AggGameNet.GossipConst.vi_exists_unique
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:55:09.02351+00:00
-- url     : https://prove2.me/submissions/6edccaa2-0099-4357-a7de-2eed3e8acc36

import Mathlib
import Definitions.hex_25.hex_88.Def_AggGameNet_GossipConst_Game
import Theorems.hex_13.hex_7e.Thm_AggGameNet_Sync_vi_exists_unique
theorem solution {N n : ℕ} (hN : 0 < N)
    (K : Fin N → Set (AggGameNet.Sync.E n))
    (F : Fin N → AggGameNet.Sync.E n → AggGameNet.Sync.E n → AggGameNet.Sync.E n)
    (h1 : AggGameNet.Sync.Assumption1 K F) (mu : ℝ) (hmu : 0 < mu)
    (hsm : AggGameNet.GossipConst.StronglyMonotone K F mu) :
    ∃ xs, AggGameNet.Gossip.IsVISol K F xs ∧
      ∀ y, AggGameNet.Gossip.IsVISol K F y → y = xs := by
  have h2 : AggGameNet.Sync.Assumption2 K F := by
    intro x x' hx hx' hne
    have h := hsm x x' hx hx'
    have hpos : 0 < ∑ i, ‖x i - x' i‖ ^ 2 := by
      apply Finset.sum_pos'
      · intro i _; exact sq_nonneg _
      · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        exact ⟨i, Finset.mem_univ i, pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hi)) 2⟩
    have hmul := mul_pos hmu hpos
    linarith [h, hmul]
  exact AggGameNet.Sync.vi_exists_unique hN K F h1 h2
