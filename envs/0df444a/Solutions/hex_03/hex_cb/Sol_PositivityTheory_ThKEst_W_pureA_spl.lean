-- Prove2me | solution 1 for PositivityTheory.ThKEst.W.pureA_spl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:46:34.725905+00:00
-- url     : https://prove2.me/submissions/0bdd8fc9-4f62-47ad-97b5-21aab727ee15

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_0c.hex_2a.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FinBound
import Definitions.hex_d9.hex_71.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatCpt
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_1b.hex_a6.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefBd
import Theorems.hex_86.hex_8d.Thm_PositivityTheory_ThKEst_W_evI_add
import Theorems.hex_4c.hex_2d.Thm_PositivityTheory_ThKEst_W_evI_fi
import Theorems.hex_ea.hex_c9.Thm_PositivityTheory_ThKEst_W_evI_re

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
theorem solution (f : (κ → mixedSpace F) → ℂ) (φ : (κ → Af F) → ℂ) (p : (κ → mixedSpace F) × (κ → Af F)) :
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
