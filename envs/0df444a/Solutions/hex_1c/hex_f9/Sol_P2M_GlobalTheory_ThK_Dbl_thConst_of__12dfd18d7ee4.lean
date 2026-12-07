-- Prove2me | solution 1 for P2M_GlobalTheory_ThK_Dbl_thConst_of__12dfd18d7ee4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:20:24.206071+00:00
-- url     : https://prove2.me/submissions/ded00afa-5ef1-4346-b456-7913d7833422

import Definitions.hex_8a.hex_11.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConst
import Definitions.hex_ae.hex_7f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstSplit
import Definitions.hex_8f.hex_9f.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoStatement
import Definitions.hex_77.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstFin
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_96.hex_82.Thm_GlobalTheory_ThK_Dbl_TC_splitModel
import Theorems.hex_5a.hex_9b.Thm_GlobalTheory_ThK_Dbl_thConst_of
import Theorems.hex_7b.hex_6c.Thm_PositivityTheory_KCo_so_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (hL : LocDist) (hG : GoodNe) (hC : ConstOfGood) (hF : Factor) (hM : MatchEx) (hT : ThetaBasic) (hD : KDecay)
    (h1 : PositivityTheory.ThKEst.GrpTop) (h2 : PositivityTheory.ThKEst.EpsOf) (h3 : PositivityTheory.ThKEst.FinVolU) (h4 : PositivityTheory.ThKF.Unimod) : ThConst :=
  thConst_of hL hG hC hF hM hT hD h1 h2 h3 h4 TC.splitModel PositivityTheory.KCo.so_statement
end GlobalTheory.ThK.Dbl
