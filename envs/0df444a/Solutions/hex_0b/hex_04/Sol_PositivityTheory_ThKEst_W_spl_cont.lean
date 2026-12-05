-- Prove2me | solution 1 for PositivityTheory.ThKEst.W.spl_cont
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:41:51.697517+00:00
-- url     : https://prove2.me/submissions/7cc15c0b-08ac-4196-a6fa-739fcd2a360c

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_0c.hex_2a.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FinBound
import Definitions.hex_d9.hex_71.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatCpt
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_1b.hex_a6.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefBd
import Theorems.hex_a3.hex_75.Thm_PositivityTheory_ThKEst_W_continuous_re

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
theorem solution : Continuous (spl F κ) := by
  show Continuous (fun p : (κ → mixedSpace F) × (κ → Af F) => fun i => re F (p.1 i) + fi F (p.2 i))
  have hfi : Continuous (fi F) := by
    show Continuous fun x : Af F => Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.pairA F 0 x
    exact continuous_const.prodMk continuous_id
  exact continuous_pi fun i => (continuous_re.comp ((continuous_apply i).comp continuous_fst)).add
    (hfi.comp ((continuous_apply i).comp continuous_snd))
