-- Prove2me | solution 1 for PositivityTheory.ThKEst.levelStructure.lc_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T23:32:45.463999+00:00
-- url     : https://prove2.me/submissions/bf973747-2f01-48b0-8b06-1790d6c04e77

import Definitions.hex_1b.hex_47.Def_Development_WeilBound_ThetaLifts_FrameEstimates_TowerRallisLemma
import Definitions.hex_42.hex_7d.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LevelA
import Definitions.hex_33.hex_81.Def_Development_WeilBound_ThetaLifts_FrameEstimates_Parity
import Definitions.hex_b7.hex_42.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_LinearIndependentOfNotMem
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_a8.hex_92.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SchrAddPt
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_99.hex_74.Thm_GlobalTheory_CompanionTheory_AdelicHeis_isLocallyConstant_fin
import Theorems.hex_1a.hex_3c.Thm_GlobalTheory_CompanionTheory_AdelicHeis_norm_eq_one
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_1d.hex_b7.Thm_GlobalTheory_WeilM_IsUnitaryOn_norm_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open PositivityTheory.ThKEst.levelStructure
open LatticeQuotientMeasure PositivityTheory.ThKF0.Grow PositivityTheory.ThKF0.Grow.Fi
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKEst.levelStructure
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) :
    IsLocallyConstant fun a : Af F => ψ ((0, a) : Ainf F × Af F) :=
  GlobalTheory.CompanionTheory.AdelicHeis.isLocallyConstant_fin (ψ.compAddMonoidHom (AddMonoidHom.inr (Ainf F) (Af F)))
    (hψ.1.comp (continuous_const.prodMk continuous_id)) fun _ => GlobalTheory.CompanionTheory.AdelicHeis.norm_eq_one ψ hψ.1 hψ.2.1 _
end PositivityTheory.ThKEst.levelStructure
