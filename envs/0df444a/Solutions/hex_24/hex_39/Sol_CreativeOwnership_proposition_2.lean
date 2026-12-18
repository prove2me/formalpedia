-- Prove2me | solution 1 for CreativeOwnership.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-18T03:21:00.52567+00:00
-- url     : https://prove2.me/submissions/306a1711-3512-421c-9a49-5bd6390ae93a

import Mathlib
import Definitions.hex_76.hex_62.Def_CreativeOwnership_Core_Permissible
import Definitions.hex_0e.hex_28.Def_CreativeOwnership_Radon_Number

open CreativeOwnership

theorem solution {d : ℕ} (g : Generator (Creation d)) (C : Set (Creation d))
    (hR : radonNumber g ≠ ⊤) (hC : radonNumber g ≤ C.encard) :
    (permissibleSet g C).Nonempty := by
  classical
  let P : ℕ → Prop := fun k =>
    ∀ D : Set (Creation d), (k : ℕ∞) ≤ D.encard → HasRadonPartition g D
  have hex : ∃ k, P k := by
    by_contra h
    push_neg at h
    apply hR
    unfold radonNumber
    apply le_antisymm le_top
    refine le_iInf₂ fun k hk => ?_
    exact absurd hk (h k)
  have hR' : radonNumber g = (Nat.find hex : ℕ∞) := by
    apply le_antisymm
    · exact iInf₂_le (Nat.find hex) (Nat.find_spec hex)
    · refine le_iInf₂ fun k hk => ?_
      exact_mod_cast Nat.find_min' hex hk
  rw [hR'] at hC
  obtain ⟨A, B, hAC, hBC, hAB, hAne, hBne, x, hxA, hxB⟩ := Nat.find_spec hex C hC
  refine ⟨x, g.monotone hAC hxA, ?_⟩
  simp only [Set.mem_iInter, cPermissibleSet]
  intro c hc
  by_cases hcA : c ∈ A
  · have hcB : c ∉ B := fun h => Set.disjoint_left.1 hAB hcA h
    refine g.monotone ?_ hxB
    intro y hy
    exact ⟨hBC hy, fun h => hcB (by rw [Set.mem_singleton_iff] at h; exact h ▸ hy)⟩
  · refine g.monotone ?_ hxA
    intro y hy
    exact ⟨hAC hy, fun h => hcA (by rw [Set.mem_singleton_iff] at h; exact h ▸ hy)⟩
