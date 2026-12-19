-- Prove2me | solution 1 for ChoresWMMS.lemma_1_active_set_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:10:10.004908+00:00
-- url     : https://prove2.me/submissions/3dafc933-e106-4aea-b19d-ee4e2d06c197

import Theorems.hex_85.hex_9f.Thm_ChoresWMMS_lemma_1_active_agent
import Theorems.hex_59.hex_c2.Thm_ChoresWMMS_lemma_1_early_groups_cheap

open ChoresWMMS Finset in
theorem solution {n m : ℕ} [NeZero n] (I : ChoresWMMS.Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (own : Fin m → Option (Fin n)) (e : Fin m) (p : ℕ)
    (hp1 : 1 ≤ p) (hpk : p ≤ numGroups I) (hLp : threshold I p ≤ (e.val : ℝ))
    (hsc : socialCost I own e.val univ < ∑ r ∈ Icc 1 p, 3 * groupTotal I r) :
    (∃ a ∈ agentsInGroups I 1 (p + 1), a ∈ activeSet I own e) ∧
      (activeSet I own e).Nonempty := by
  have hcl := (lemma_1_early_groups_cheap I hI p hp1 hpk e hLp).2
  obtain ⟨a, ha, hact⟩ := lemma_1_active_agent I hI.1 own e p hcl hsc
  exact ⟨⟨a, ha, hact⟩, ⟨a, hact⟩⟩
