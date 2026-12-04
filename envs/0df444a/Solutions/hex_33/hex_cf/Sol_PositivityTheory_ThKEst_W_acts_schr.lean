-- Prove2me | solution 1 for PositivityTheory.ThKEst.W.acts_schr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:01:43.815691+00:00
-- url     : https://prove2.me/submissions/1c9f82f1-2485-4eed-abe4-7265738c5450

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_19.hex_cb.Def_Development_WeilBound_ThetaLifts_FrameEstimates_RankIffRight
import Definitions.hex_cf.hex_be.Def_Development_WeilBound_ThetaLifts_FrameEstimates_HermitianFormDetNeZero
import Theorems.hex_a5.hex_37.Thm_PositivityTheory_ThKEst_W_indep_of_rest
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_a3.hex_46.Thm_PositivityTheory_ThKEst_W_offP_eq
import Theorems.hex_a9.hex_6d.Thm_PositivityTheory_ThKEst_W_schr_tens
import Theorems.hex_32.hex_c0.Thm_PositivityTheory_ThKEst_W_schr_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
open scoped TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open PositivityTheory.ThKEst.W
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {v : Pl F}
namespace PositivityTheory.ThKEst.W
theorem _root_.solution (ψ : AddChar (AF F) ℂ) {w : (κ → AF F) × (κ → AF F)} (hw : ep v • w = w) (φ : (κ → Fv F v) → ℂ) :
    Acts (evFin F v) (schr ψ w) φ (schr (psv v ψ) (evP v w) φ) := fun r hr => by
  rw [schr_tens ψ w _ (indep_of_rest hr), offP_eq, sub_smul, hw, one_smul, sub_self, schr_zero]
end PositivityTheory.ThKEst.W
