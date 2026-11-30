-- Prove2me | solution 1 for IxMeans.MeansPack.sum_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:24:39.595472+00:00
-- url     : https://prove2.me/submissions/587c911a-0e19-4e35-8df2-fc512d61f639

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply



set_option autoImplicit false
noncomputable section
open Finset
open IxMeans
open IxMeans.MeansPack
variable {Tau ι : Type} [Fintype Tau] [Fintype ι] (P : MeansPack Tau ι)
namespace IxMeans.MeansPack
theorem _root_.solution : ∑ p ∈ P.Sp, P.ap p * Real.log p =
    (P.Up + P.Pa) * ∑ p ∈ P.SB, (P.cpp p + C7 * P.vdd p) * Real.log p := by
  have h1 : ∑ p ∈ P.SB, P.ap p * Real.log p = ∑ p ∈ P.Sp, P.ap p * Real.log p := by
    apply Finset.sum_subset (fun p hp => Finset.mem_union_right _ hp)
    intro p _ hp
    simp only [ap, if_neg hp, zero_mul]
  rw [← h1, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [ap, if_pos hp]
  ring
end IxMeans.MeansPack
