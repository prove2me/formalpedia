-- Prove2me | solution 1 for CreativeOwnership.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T02:51:01.585779+00:00
-- url     : https://prove2.me/submissions/ef7a59f2-8a3a-4e79-87ec-6f666e044ead

import Mathlib
import Definitions.hex_76.hex_62.Def_CreativeOwnership_Core_Permissible

open CreativeOwnership

theorem solution {d : ℕ} (g : Generator (Creation d)) :
    (∀ C D : Set (Creation d), C ⊆ D → permissibleSet g C ⊆ permissibleSet g D) ∧
      ∀ C : Set (Creation d), g (permissibleSet g C) = permissibleSet g C := by
  refine ⟨?_, ?_⟩
  · intro C D hCD x hx
    simp only [permissibleSet, cPermissibleSet, Set.mem_inter_iff, Set.mem_iInter] at hx ⊢
    obtain ⟨hxC, hxc⟩ := hx
    refine ⟨g.monotone hCD hxC, fun c hc => ?_⟩
    by_cases hcC : c ∈ C
    · exact g.monotone (Set.sdiff_subset_sdiff_left hCD) (hxc c hcC)
    · have : C ⊆ D \ {c} := fun y hy => ⟨hCD hy, fun h => hcC (by rw [Set.mem_singleton_iff] at h; rwa [← h])⟩
      exact g.monotone this hxC
  · intro C
    apply le_antisymm
    · intro x hx
      simp only [permissibleSet, cPermissibleSet, Set.mem_inter_iff, Set.mem_iInter]
      refine ⟨?_, fun c hc => ?_⟩
      · have h1 : permissibleSet g C ⊆ g C := Set.inter_subset_left
        have := g.monotone h1 hx
        rwa [g.idempotent] at this
      · have h1 : permissibleSet g C ⊆ g (C \ {c}) := by
          intro y hy
          simp only [permissibleSet, cPermissibleSet, Set.mem_inter_iff, Set.mem_iInter] at hy
          exact hy.2 c hc
        have := g.monotone h1 hx
        rwa [g.idempotent] at this
    · exact g.le_closure _
