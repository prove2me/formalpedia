-- Prove2me | solution 1 for IxMeans.MeansTie.upDef_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:36:48.763162+00:00
-- url     : https://prove2.me/submissions/e4a208b9-aded-4ec8-ae4c-6e081a9e1984

import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Definitions.hex_1e.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_MeansTie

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
theorem _root_.solution (N p A T D : ℕ) (c0 : ℝ) (u : Fin N → ℝ) (i : Fin N) :
    upDef N p A T D c0 u i = firstGapVector N p A T D c0 u i + if (i : ℕ) < p then 0 else 3 * N := by
  unfold upDef de
  split_ifs <;> push_cast <;> ring
end IxMeans.MeansTie
