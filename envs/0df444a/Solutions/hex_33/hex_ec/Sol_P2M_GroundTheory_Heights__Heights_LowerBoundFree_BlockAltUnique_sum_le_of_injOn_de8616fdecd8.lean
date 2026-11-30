-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_sum_le_of_injOn_de8616fdecd8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:21:38.527278+00:00
-- url     : https://prove2.me/submissions/eccec4f0-86da-47d4-be98-7c5f9ca5b9de

import Mathlib
import Definitions.hex_d5.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagIntProjection
import Definitions.hex_67.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlockAltUnique
import Theorems.hex_3f.hex_e2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BlockAltUnique_sum_range_card_le_82dc3574b3f5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial Equiv
open GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
theorem _root_.solution {ι : Type*} (B : Finset ι) (f g : ι → ℕ) (hf : Set.InjOn f B)
    (hg : Set.InjOn g B) (hgB : ∀ i ∈ B, g i < B.card) :
    ∑ i ∈ B, g i ≤ ∑ i ∈ B, f i ∧ ((∃ i ∈ B, B.card ≤ f i) → ∑ i ∈ B, g i < ∑ i ∈ B, f i) := by
  classical
  have hgi : B.image g = Finset.range B.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (hgB i hi)
    · rw [Finset.card_range, Finset.card_image_of_injOn hg]
  have hfc : (B.image f).card = B.card := Finset.card_image_of_injOn hf
  have e1 : ∑ i ∈ B, g i = ∑ x ∈ B.image g, x := (Finset.sum_image (f := fun x => x) hg).symm
  have e2 : ∑ i ∈ B, f i = ∑ x ∈ B.image f, x := (Finset.sum_image (f := fun x => x) hf).symm
  rw [e1, e2, hgi]
  have := sum_range_card_le (B.image f)
  rw [hfc] at this
  exact ⟨this.1, fun ⟨i, hi, hci⟩ => this.2 ⟨f i, Finset.mem_image_of_mem f hi, hci⟩⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.BlockAltUnique
