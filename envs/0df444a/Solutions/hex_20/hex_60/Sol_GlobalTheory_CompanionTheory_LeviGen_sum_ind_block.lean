-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeviGen.sum_ind_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:42:39.846625+00:00
-- url     : https://prove2.me/submissions/ef3b8968-8752-4d71-8281-1485045e1e64

import Mathlib
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_1a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AdelicHaarFiniteInfiniteProduct
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_0e.hex_50.Thm_GlobalTheory_CompanionTheory_LeviGen_ind_apply
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeviGen
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
namespace GlobalTheory.CompanionTheory.LeviGen
theorem _root_.solution {A : Type} [CommRing A] {r : ℕ} (T : Finset (Fin r)) :
    ∑ k ∈ T, (ind (block T k) : Fin r → A) = ind (upTo T) := by
  classical
  funext i
  rw [Finset.sum_apply]
  by_cases hi : i ∈ upTo T
  · have hne : (T.filter (i ≤ ·)).Nonempty := by
      obtain ⟨k, hk, hik⟩ := hi
      exact ⟨k, Finset.mem_filter.2 ⟨hk, hik⟩⟩
    set k0 := (T.filter (i ≤ ·)).min' hne
    have hk0 : k0 ∈ T.filter (i ≤ ·) := Finset.min'_mem _ hne
    have hk0T : k0 ∈ T := (Finset.mem_filter.1 hk0).1
    have hik0 : i ≤ k0 := (Finset.mem_filter.1 hk0).2
    have hmin : ∀ t ∈ T, i ≤ t → k0 ≤ t := fun t ht hit => Finset.min'_le _ _ (Finset.mem_filter.2 ⟨ht, hit⟩)
    have hb : ∀ k ∈ T, (i ∈ block T k ↔ k = k0) := by
      intro k hk
      constructor
      · rintro ⟨h1, h2⟩
        refine le_antisymm ?_ (hmin k hk h1)
        by_contra hlt
        exact absurd (h2 k0 hk0T (lt_of_not_ge hlt)) (not_lt.2 hik0)
      · rintro rfl
        exact ⟨hik0, fun t ht htk => lt_of_not_ge fun hit => absurd (hmin t ht hit) (not_le.2 htk)⟩
    rw [Finset.sum_eq_single_of_mem k0 hk0T, ind_apply, ind_apply, if_pos ((hb k0 hk0T).2 rfl), if_pos hi]
    intro k hk hkk
    rw [ind_apply, if_neg fun h => hkk ((hb k hk).1 h)]
  · rw [ind_apply, if_neg hi]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [ind_apply, if_neg fun h => hi ⟨k, hk, h.1⟩]
end GlobalTheory.CompanionTheory.LeviGen
