-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.sum_fac_LL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:49:28.394279+00:00
-- url     : https://prove2.me/submissions/59f40ad0-e696-49f7-b7c4-1f234066cdb9

import Definitions.hex_48.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumMemLaSet
import Definitions.hex_78.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumTotalLoss
import Theorems.hex_ee.hex_46.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_one_le_bin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {n' r : ℕ} [NeZero n'] {X : Dat n' r} {p K : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (F : SumFacts X p K) (h5 : 0 ≤ 1 - 5 / X.Y) (h1 : 0 ≤ 1 - 1 / X.Y) (h1' : 1 - 1 / X.Y ≤ 1)
    (hr0 : 0 ≤ 1 - (r : ℝ) / (2 * X.Y)) (hr1 : 1 - (r : ℝ) / (2 * X.Y) ≤ 1) (t : Fin n') (ht : t ∈ X.F.TT) :
    sumEta r X.Y * sumBin r K (X.deg t) ≤ sumBin r K (X.a' p K t) := by
  refine le_trans ?_ (F.compA t ht)
  have hb : 0 ≤ sumBin r K (X.deg t) := zero_le_one.trans (sum_one_le_bin _ _ _)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ hb
  unfold sumEta
  have : (1 - 5 / X.Y) * (1 - 1 / X.Y) ≤ 1 - 5 / X.Y := by nlinarith
  nlinarith [mul_nonneg h5 h1]
end Formalism.MainNotions.SelectionLemmas.Pf
