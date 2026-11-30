-- Prove2me | solution 1 for IxMeans.MeansTie.first_gap_vector_difference
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:38:11.229958+00:00
-- url     : https://prove2.me/submissions/33e44610-259e-46da-b903-10ef1d79466c

import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie
import Theorems.hex_3b.hex_e2.Thm_IxMeans_MeansTie_anchored_gap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open IxMeans IxMeans.MeansTie
namespace IxMeans.MeansTie
theorem _root_.solution (N p A T D : ℕ) (c0 : ℝ) (u : Fin N → ℝ) (k : ℕ) (h : k + 1 < N) :
    firstGapVector N p A T D c0 u ⟨k, by omega⟩ - firstGapVector N p A T D c0 u ⟨k + 1, h⟩ =
      ((⌊((u ⟨k, by omega⟩ - c0 * de N p ⟨k, by omega⟩ - kap N p ⟨k, by omega⟩) -
          (u ⟨k + 1, h⟩ - c0 * de N p ⟨k + 1, h⟩ - kap N p ⟨k + 1, h⟩)) / ((T : ℝ) + D + 1)⌋ : ℤ) : ℝ) := by
  unfold firstGapVector
  rw [anchored_gap _ _ _ h]
  unfold firstVectorGaps gap uMinus
  rw [dif_pos h]
end IxMeans.MeansTie
