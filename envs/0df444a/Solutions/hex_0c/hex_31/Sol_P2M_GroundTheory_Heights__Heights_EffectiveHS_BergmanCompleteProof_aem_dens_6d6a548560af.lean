-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_BergmanCompleteProof_aem_dens_6d6a548560af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:52.475146+00:00
-- url     : https://prove2.me/submissions/a27a4a20-7936-452f-b9e6-faaca88ce631

import Mathlib
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsBergmanComplete
import Definitions.hex_cc.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsTopDensityChart
import Definitions.hex_30.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsLocUnifAnalytic
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Definitions.hex_d0.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPolydiscSubmean
import Definitions.hex_8c.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PBergmanComplete
import Theorems.hex_22.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_of_continuousOn_8e622981f183
import Theorems.hex_9a.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_continuousOn_of_holoOn_af5c37a2d23c
import Theorems.hex_62.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_MulTower_Raises_pow_f43fcada5b6c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.EffectiveHS
open MeasureTheory Set Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
  GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
open GroundTheory.Heights₂.Heights.EffectiveHS.BergmanCompleteProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
namespace GroundTheory.Heights₂.Heights.EffectiveHS.BergmanCompleteProof
theorem _root_.solution (A : FinHolAtlas D U) (ψ : Fin A.n → U → ℝ)
    (hψc : ∀ k, ContinuousOn (ψ k ∘ (A.chart k).symm) (A.chart k).target) (k : Fin A.n)
    {u : U → ℂ} (hu : A.HoloOn (A.chart k).source u) :
    AEMeasurable (fun y => ENNReal.ofReal (2 ^ D * ‖u ((A.chart k).symm y)‖ ^ 2 *
      Real.exp (-ψ k ((A.chart k).symm y)))) (volume.restrict (piece A k)) := by
  refine ExtensionProof.aem_of_continuousOn A k ?_
  have h1 := ExtensionProof.continuousOn_of_holoOn A k hu
  exact ENNReal.continuous_ofReal.comp_continuousOn
    ((continuousOn_const.mul (h1.norm.pow 2)).mul (hψc k).neg.rexp)
end GroundTheory.Heights₂.Heights.EffectiveHS.BergmanCompleteProof
