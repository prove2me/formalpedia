-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_EffectiveHS_exSJac_adc158195b77
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:01:07.147699+00:00
-- url     : https://prove2.me/submissions/c80438f3-20cb-4bfa-b6f7-4e50172a1970

import Mathlib
import Definitions.hex_ba.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Statements
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_af.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_EffectiveHilbertSamuel_Inhabitants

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
open MeasureTheory Set ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GroundTheory.Heights₂.Heights.HilbertSamuel
open scoped ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights.EffectiveHS
theorem _root_.solution (c : Fin (flatAtlas 1).n) (x : Fin 1 → ℂ) :
    sJac (flatAtlas 1) (fun i => lin exE (exC i)) c x = 1 := by
  simp only [sJac, sJacMap, exSMap, fderiv_id]
  rw [ContinuousLinearMap.coe_id, LinearMap.det_id]
end GroundTheory.Heights₂.Heights.EffectiveHS
