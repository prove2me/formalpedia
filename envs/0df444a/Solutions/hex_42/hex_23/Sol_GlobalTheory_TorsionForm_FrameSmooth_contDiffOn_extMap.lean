-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FrameSmooth.contDiffOn_extMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:40:57.217343+00:00
-- url     : https://prove2.me/submissions/e89dc040-94e7-4f91-ac79-b435098ea843

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAt
import Theorems.hex_0b.hex_b0.Thm_GlobalTheory_TorsionForm_FrameSmooth_contDiffOn_genProd
import Theorems.hex_1e.hex_17.Thm_GlobalTheory_TorsionForm_FrameSmooth_extMap_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
namespace GlobalTheory.TorsionForm.FrameSmooth
theorem _root_.solution {m : ℕ} {φ : E → Matrix (Fin m) (Fin m) ℂ} (hφ : EntSmooth φ B) :
    ContDiffOn ℝ ∞ (fun b => extMap (φ b)) B := by
  simp only [extMap_eq_sum]
  refine ContDiffOn.sum fun S _ => ?_
  exact ((ContinuousLinearMap.smulRightL ℂ (Ext m) (Ext m)
    (ContinuousLinearMap.proj S)).restrictScalars ℝ).contDiff.comp_contDiffOn (contDiffOn_genProd hφ S)
end GlobalTheory.TorsionForm.FrameSmooth
