-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseResolution_proof_5ad73702d92d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:41:49.648918+00:00
-- url     : https://prove2.me/submissions/ac06c250-acea-4077-b2e7-b24cbbdded7d

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_a4.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjectiveVolume
import Definitions.hex_38.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseResolution
import Theorems.hex_c0.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseResolution_isSmoothVolume_fs_2b9b084c66c4
import Theorems.hex_29.hex_08.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseResolution_lift_self_eq_ba3f3cd778fd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set
  GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.CP
noncomputable section
open VeroneseResolution
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace VeroneseResolution
theorem _root_.solution : VeroneseResolution.Statement := by
  intro D _
  refine ⟨⊤, res D, CP.instMeasurableSpace, CP.instBorelSpace, fsMeasure D, isSmoothVolume_fs D,
    fun g hg => ?_⟩
  have key : ∀ p : CP D, g (lift p p) = g (Veronese.map D p.rep) := fun p => by
    rw [lift_self_eq p]
    exact hg _ _ (pow_ne_zero _ (inv_ne_zero (rep_apply_ne_zero (mem_chartDomain_chartIndex p))))
  exact integral_congr_ae (Filter.Eventually.of_forall key)
end VeroneseResolution
end GroundTheory.Heights₂.Heights.HilbertSamuel
