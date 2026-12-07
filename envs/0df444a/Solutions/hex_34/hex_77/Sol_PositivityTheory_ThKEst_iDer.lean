-- Prove2me | solution 1 for PositivityTheory.ThKEst.iDer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:51:23.04023+00:00
-- url     : https://prove2.me/submissions/fabefb1e-ef97-425d-9922-19b2b6a78e80

import Definitions.hex_7c.hex_a5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_WeilConv
import Definitions.hex_bd.hex_b4.Def_Development_WeilBound_ThetaLifts_FrameEstimates_OneMemLines
import Definitions.hex_d7.hex_b2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_DomContinuous
import Definitions.hex_08.hex_39.Def_Development_WeilBound_ThetaLifts_FrameEstimates_IInvOfParts
import Definitions.hex_a8.hex_92.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SchrAddPt
import Definitions.hex_73.hex_85.Def_Development_WeilBound_ThetaLifts_FrameEstimates_UMGLin
import Definitions.hex_f0.hex_3b.Def_Development_WeilBound_ThetaLifts_FrameEstimates_UMGSmooth
import Definitions.hex_b9.hex_29.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LinDer
import Definitions.hex_45.hex_33.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LineGen
import Definitions.hex_cd.hex_8b.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LineEx
import Definitions.hex_eb.hex_b5.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapidOf
import Definitions.hex_80.hex_a1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SigRapid
import Definitions.hex_67.hex_f1.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CuspRapid
import Theorems.hex_b4.hex_24.Thm_PositivityTheory_ThKEst_iDer_of
import Theorems.hex_c5.hex_01.Thm_PositivityTheory_ThKEst_iInv_of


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKEst
theorem _root_.solution (hB : ThetaBasic) (hO : PositivityTheory.ThKF.ArchOp) (hL : PositivityTheory.ThKF.ArchLie) : IDer := iDer_of hB hO hL (iInv_of hB)
end PositivityTheory.ThKEst
