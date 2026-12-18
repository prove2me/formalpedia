-- Prove2me | solution 1 for CreativeOwnership.proposition_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:09:38.562585+00:00
-- url     : https://prove2.me/submissions/0c440188-415a-458c-b36b-cdc86fc3df1d

import Mathlib
import Definitions.hex_b6.hex_53.Def_CreativeOwnership_Groups_Protected

open CreativeOwnership

theorem solution {d : ℕ} (g : Generator (Creation d)) (𝒜 : Set (Set (Creation d))) :
    (∀ C D : Set (Creation d), C ⊆ D →
        protectedPermissibleSet g 𝒜 C ⊆ protectedPermissibleSet g 𝒜 D) ∧
      ∀ C : Set (Creation d), g (protectedPermissibleSet g 𝒜 C) = protectedPermissibleSet g 𝒜 C := by
  refine ⟨fun C D hCD => ?_, fun C => ?_⟩
  · intro x hx
    simp only [protectedPermissibleSet, Set.mem_inter_iff, Set.mem_iInter] at hx ⊢
    exact ⟨g.monotone hCD hx.1, fun A hA => g.monotone (Set.diff_subset_diff_left hCD) (hx.2 A hA)⟩
  · apply le_antisymm _ (g.le_closure _)
    intro x hx
    simp only [protectedPermissibleSet, Set.mem_inter_iff, Set.mem_iInter]
    refine ⟨?_, fun A hA => ?_⟩
    · have h1 : protectedPermissibleSet g 𝒜 C ⊆ g C := Set.inter_subset_left
      have := g.monotone h1 hx
      rwa [g.idempotent] at this
    · have h1 : protectedPermissibleSet g 𝒜 C ⊆ g (C \ A) := by
        intro y hy
        simp only [protectedPermissibleSet, Set.mem_inter_iff, Set.mem_iInter] at hy
        exact hy.2 A hA
      have := g.monotone h1 hx
      rwa [g.idempotent] at this
