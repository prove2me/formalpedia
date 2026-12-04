-- Prove2me | solution 1 for IxMeans.MeansTie2.least_multiple_eight_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:20:49.873378+00:00
-- url     : https://prove2.me/submissions/c9aeae01-70a7-4652-8552-7c2de468f4e5

import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie
import Definitions.hex_fb.hex_9a.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansBridge
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_e6.hex_54.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeastMultipleEightGeBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR.Links Formalism.IndefR.Obj
open IxMeans IxMeans.MeansTie2
open IxMeans IxMeans.MeansTie
namespace IxMeans.MeansTie2
theorem _root_.solution (f r jp c : ℕ) (h8 : 8 ∣ c) (hc : zeroConstantLowerBound f r jp ≤ c) : leastMultipleEightBound f r jp ≤ c := by
  obtain ⟨t, rfl⟩ := h8
  unfold leastMultipleEightBound
  omega
end IxMeans.MeansTie2
