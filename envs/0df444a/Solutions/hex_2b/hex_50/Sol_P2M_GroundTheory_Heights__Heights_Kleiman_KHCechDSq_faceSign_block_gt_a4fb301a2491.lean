-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_faceSign_block_gt_a4fb301a2491
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:40:41.577632+00:00
-- url     : https://prove2.me/submissions/bb9f871a-032a-4f17-bab8-45220fa70542

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_49.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHCechDSq
import Theorems.hex_0e.hex_59.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHCechDSq_rem_ne_ce3525b63774

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
theorem _root_.solution (I : ∀ k, Finset (ι k)) {k k' : K} (hk : k < k') (i : ι k) (i' : ι k') :
    KH.faceSign (rem I ⟨k', i'⟩) k i = KH.faceSign I k i := by
  unfold KH.faceSign
  rw [rem_ne I i' hk.ne, Finset.sum_congr rfl fun l hl =>
    by rw [rem_ne I i' ((Finset.mem_filter.1 hl).2.trans hk).ne]]
end GroundTheory.Heights₂.Heights.Kleiman.KHCechDSq
