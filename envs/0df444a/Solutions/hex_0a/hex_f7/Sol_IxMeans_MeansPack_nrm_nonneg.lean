-- Prove2me | solution 1 for IxMeans.MeansPack.nrm_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:27:44.705608+00:00
-- url     : https://prove2.me/submissions/c7f0f5e2-6a7d-490c-a817-f0dc586b122f

import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_5e.hex_f0.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_PackedMeans_IndexMeans_MeansPf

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
open IxMeans
open IxMeans.MeansPack
variable {Tau ι : Type} [Fintype Tau] [Fintype ι] (P : MeansPack Tau ι)
namespace IxMeans.MeansPack
theorem _root_.solution (v : Tau → Fin P.N → ℝ) : 0 ≤ P.nrm v :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
end IxMeans.MeansPack
