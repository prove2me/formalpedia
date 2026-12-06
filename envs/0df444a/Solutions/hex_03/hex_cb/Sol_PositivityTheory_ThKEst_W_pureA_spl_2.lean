-- Prove2me | solution 2 for PositivityTheory.ThKEst.W.pureA_spl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T02:00:16.096496+00:00
-- url     : https://prove2.me/submissions/0e93bb79-31f7-4f1d-8ed1-0e4eb7f61cd2

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_0c.hex_2a.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FinBound
import Definitions.hex_d9.hex_71.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatCpt
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_1b.hex_a6.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefBd
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_86.hex_8d.Thm_PositivityTheory_ThKEst_W_evI_add
import Theorems.hex_4c.hex_2d.Thm_PositivityTheory_ThKEst_W_evI_fi
import Theorems.hex_ea.hex_c9.Thm_PositivityTheory_ThKEst_W_evI_re
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK NumberField.mixedEmbedding
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
open scoped TensorProduct ENNReal NNReal Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open PositivityTheory.ThKEst.W
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKEst.W
theorem _root_.solution (f : (κ → mixedSpace F) → ℂ) (φ : (κ → Af F) → ℂ) (p : (κ → mixedSpace F) × (κ → Af F)) :
    pureA F f φ (spl F κ p) = f p.1 * φ p.2 := by
  show f (fun i => evI F (spl F κ p i)) * φ (fun i => (spl F κ p i).2) = f p.1 * φ p.2
  congr 1
  · congr 1
    funext i
    show evI F (re F (p.1 i) + fi F (p.2 i)) = p.1 i
    rw [evI_add, evI_re, evI_fi, add_zero]
  · congr 1
    funext i
    show (re F (p.1 i)).2 + (fi F (p.2 i)).2 = p.2 i
    exact zero_add _
end PositivityTheory.ThKEst.W
