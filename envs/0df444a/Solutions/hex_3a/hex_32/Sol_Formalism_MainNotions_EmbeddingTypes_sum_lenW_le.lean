-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.sum_lenW_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:17:58.67308+00:00
-- url     : https://prove2.me/submissions/f13d7234-1950-40ad-8996-4a1467178f72

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution {P : Type} [DecidableEq P] (row col : Finset P) (hd : Disjoint row col)
    (lenW colB rowB : P → ℚ) (back : P → P) (hback : ∀ v ∈ row, back v ∈ col)
    (hinj : Set.InjOn back row) (hcol : ∀ u ∈ col, lenW u ≤ colB u)
    (hrow : ∀ v ∈ row, lenW v ≤ rowB (back v)) (hnn : ∀ u ∈ col, 0 ≤ rowB u) :
    ∑ w ∈ row ∪ col, lenW w ≤ ∑ u ∈ col, (colB u + rowB u) := by
  rw [Finset.sum_union hd, Finset.sum_add_distrib]
  have h1 : ∑ v ∈ row, lenW v ≤ ∑ v ∈ row, rowB (back v) := Finset.sum_le_sum hrow
  have h2 : ∑ u ∈ row.image back, rowB u = ∑ v ∈ row, rowB (back v) := by
    apply Finset.sum_image
    intro x hx y hy hxy
    exact hinj hx hy hxy
  have h3 : ∑ u ∈ row.image back, rowB u ≤ ∑ u ∈ col, rowB u := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro u hu
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
      exact hback v hv
    · intro u hu _
      exact hnn u hu
  have h4 : ∑ u ∈ col, lenW u ≤ ∑ u ∈ col, colB u := Finset.sum_le_sum hcol
  linarith
end Formalism.MainNotions.EmbeddingTypes
