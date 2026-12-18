-- Prove2me | solution 1 for CreativeOwnership.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:09:38.530651+00:00
-- url     : https://prove2.me/submissions/cf1c7de1-c182-41a5-9e55-e1c50acd26e1

import Mathlib
import Definitions.hex_b6.hex_53.Def_CreativeOwnership_Groups_Protected

open CreativeOwnership

theorem solution {d : ℕ} (g : Generator (Creation d)) (C : Set (Creation d))
    (𝒜 ℬ : Set (Set (Creation d))) (h : IsRicher 𝒜 ℬ) :
    protectedPermissibleSet g 𝒜 C ⊆ protectedPermissibleSet g ℬ C := by
  intro x hx
  simp only [protectedPermissibleSet, Set.mem_inter_iff, Set.mem_iInter] at hx ⊢
  refine ⟨hx.1, fun B hB => ?_⟩
  obtain ⟨A, hA, hBA⟩ := h B hB
  exact g.monotone (Set.diff_subset_diff_right hBA) (hx.2 A hA)
