-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_wt_fe061d41de2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:15:52.412239+00:00
-- url     : https://prove2.me/submissions/6772627c-0847-4c16-bddc-71938cd0825b

import Mathlib
import Definitions.hex_c7.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtDelta
import Definitions.hex_bd.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtCompact
import Definitions.hex_bb.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_StatementsExtNonInt
import Definitions.hex_54.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_PExtension
import Theorems.hex_a4.hex_72.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_contOn_e_1d64a2b4cf8d
import Theorems.hex_58.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_contOn_e__e0368987e20e
import Theorems.hex_f7.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_EffectiveHS_ExtensionProof_aem_fsWeight_10b447693fc3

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
open GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
variable {D : ℕ} {U : Type} [TopologicalSpace U]
variable {X : EmbDatum D}
namespace GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
theorem _root_.solution (X : EmbDatum D) (m : ℕ) (k : Fin X.A.n) :
    AEMeasurable (fun y => X.wt m k ((X.A.chart k).symm y)) (volume.restrict (piece X.A k)) := by
  simp only [EmbDatum.wt]
  exact (aem_fsWeight X.A k X.e₂ fun i => contOn_e₂ X i k).add
    ((aem_fsWeight X.A k X.e fun i => contOn_e X i k).const_mul _)
end GroundTheory.Heights₂.Heights.EffectiveHS.ExtensionProof
