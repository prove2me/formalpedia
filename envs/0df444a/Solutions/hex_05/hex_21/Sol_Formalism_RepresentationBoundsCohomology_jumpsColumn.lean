-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.jumpsColumn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:59:26.502065+00:00
-- url     : https://prove2.me/submissions/be833e04-3e52-4202-9044-eba2d892ba73

import Definitions.hex_21.hex_3a.Def_Formalism_WachLatticeTwists_Statement
import Definitions.hex_3b.hex_2b.Def_Formalism_WachLatticeTwists_TorsionLengthCounts_CardFilterAddLeOfNone
import Theorems.hex_f8.hex_a3.Thm_Formalism_RepresentationBoundsCohomology_card_filter_add_le_of_none

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology
namespace Formalism.RepresentationBoundsCohomology
theorem _root_.solution : Formalism.RepresentationBoundsCohomology.StatJumpsColumn := by
  intro ι _ cloud lows m j h0 hc hl hj hh
  have hτ : ∀ τ, negCount (cloud τ + lows τ) ≤ m := fun τ => by
    unfold negCount
    exact (card_filter_add_le_of_none _ _ _ fun u hu => not_lt.2 (hc τ u hu).le).trans (hl τ)
  calc j = ∑ τ, negCount (cloud τ + lows τ) := by rw [hj, hh, zero_add]
    _ ≤ ∑ _τ : ι, m := Finset.sum_le_sum fun τ _ => hτ τ
    _ = Fintype.card ι * m := by simp
end Formalism.RepresentationBoundsCohomology
