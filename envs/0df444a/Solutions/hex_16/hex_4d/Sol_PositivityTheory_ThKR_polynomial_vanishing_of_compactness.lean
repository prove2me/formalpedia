-- Prove2me | solution 1 for PositivityTheory.ThKR.polynomial_vanishing_of_compactness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:34:57.072738+00:00
-- url     : https://prove2.me/submissions/d513d273-2742-472d-81dc-58311b2b146b

import Mathlib
import Definitions.hex_46.hex_0b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BotAsm
import Definitions.hex_11.hex_92.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NormZeta
import Definitions.hex_18.hex_a8.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CoefLine
import Definitions.hex_7e.hex_cf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HermCpt
import Definitions.hex_7b.hex_65.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerHalf
import Definitions.hex_f0.hex_07.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrInert
import Definitions.hex_dc.hex_32.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocUnrSplit
import Definitions.hex_58.hex_55.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FinLevel
import Definitions.hex_ce.hex_61.Def_Development_WeilBound_ThetaLifts_LatticeBasics_CartanBound2
import Definitions.hex_39.hex_8c.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtIntOf
import Definitions.hex_77.hex_44.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EisCont
import Definitions.hex_e9.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameConj
import Definitions.hex_ac.hex_15.Def_Development_WeilBound_ThetaLifts_LatticeBasics_BadFactor
import Definitions.hex_70.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_NearUnits
import Definitions.hex_7e.hex_35.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PresDOf
import Definitions.hex_98.hex_4b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsFin
import Definitions.hex_77.hex_db.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstFin
import Definitions.hex_17.hex_c2.Def_Development_WeilBound_ThetaLifts_LatticeBasics_LocDist
import Definitions.hex_00.hex_58.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OrthAn
import Definitions.hex_7e.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_OffOpen
import Definitions.hex_fa.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HeightGLLe
import Definitions.hex_b4.hex_4b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_SiegelWeilAnisoOf
import Definitions.hex_8d.hex_ea.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_UnitaryDensity_EqTopOfLines
import Definitions.hex_09.hex_80.Def_Development_WeilBound_ThetaLifts_Reductions_TopPolarZero_PolZero
import Theorems.hex_ba.hex_a6.Thm_GlobalTheory_ThK_Dbl_boxSec_of
import Theorems.hex_8a.hex_49.Thm_GlobalTheory_ThK_Dbl_coefLine_of
import Theorems.hex_ba.hex_a4.Thm_GlobalTheory_ThK_Dbl_cptAll_of
import Theorems.hex_d2.hex_88.Thm_GlobalTheory_ThK_Dbl_dblW
import Theorems.hex_4b.hex_36.Thm_GlobalTheory_ThK_Dbl_eisContinues_of
import Theorems.hex_71.hex_28.Thm_GlobalTheory_ThK_Dbl_finLevel
import Theorems.hex_77.hex_03.Thm_GlobalTheory_ThK_Dbl_frameConj
import Theorems.hex_bd.hex_c2.Thm_GlobalTheory_ThK_Dbl_goodNe
import Theorems.hex_54.hex_7c.Thm_GlobalTheory_ThK_Dbl_hgtEx_of
import Theorems.hex_d8.hex_1c.Thm_GlobalTheory_ThK_Dbl_hgtInt_of
import Theorems.hex_bf.hex_c7.Thm_GlobalTheory_ThK_Dbl_locDist
import Theorems.hex_8c.hex_16.Thm_GlobalTheory_ThK_Dbl_pairsIrr
import Theorems.hex_5e.hex_ad.Thm_GlobalTheory_ThK_Dbl_pairsStable
import Theorems.hex_7b.hex_8a.Thm_GlobalTheory_ThK_Dbl_polSch
import Theorems.hex_1a.hex_82.Thm_GlobalTheory_ThK_Dbl_polZero_of
import Theorems.hex_1b.hex_ce.Thm_GlobalTheory_ThK_Dbl_siegelWeilAniso_of
import Theorems.hex_10.hex_6d.Thm_GlobalTheory_ThK_Dbl_stab2Cpt
import Theorems.hex_4e.hex_92.Thm_GlobalTheory_ThK_Dbl_swFull_of
import Theorems.hex_90.hex_2f.Thm_P2M_GlobalTheory_ThK_Dbl_hermLine_of__f1e4464f256b
import Theorems.hex_1c.hex_f9.Thm_P2M_GlobalTheory_ThK_Dbl_thConst_of__12dfd18d7ee4
import Theorems.hex_72.hex_9b.Thm_PositivityTheory_SA_constOfGood


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKEst (GrpTop EpsOf SiegelAll FinVolU)
open PositivityTheory.ThKF (Unimod ArchOp ICont PureAct CartanConj CartanMove)
namespace GlobalTheory.ThK.Dbl
namespace _root_.PositivityTheory.ThKR
theorem _root_.solution (p0 : SiegelWeilStd) (p2 : EisBL) (p5 : GlobalTheory.Published.HeckeLEntireAndNonzeroAtOne)
    (hN : NonZeroAn) (hF : Factor) (hM : MatchEx) (hB : ThetaBasic) (hW : WeilConv) (hD : KDecay) (hI : ICont)
    (g1 : GrpTop) (g2 : EpsOf) (g3 : SiegelAll) (g4 : FinVolU) (g5 : Unimod) : PolZero :=
  have p1 := siegelWeilAniso_of p0 frameConj finLevel stab2Cpt
  have hc := cptAll_of g1 g2 g3 g4 g5
  have l1 := boxSec_of finLevel stab2Cpt
  have l6 := pairsStable
  polZero_of hc (hermLine_of' hc l6 pairsIrr hF hN hW hB hI hM)
    (coefLine_of (swFull_of p1.1 (eisContinues_of p2 frameConj) l1) l1 dblW (hgtEx_of stab2Cpt) (hgtInt_of stab2Cpt) stab2Cpt hc l6 hM
      hB hI polSch)
    (thConst_of' locDist goodNe (PositivityTheory.SA.constOfGood p5) hF hM hB hD g1 g2 g4 g5) hN hM hB hI polSch
end _root_.PositivityTheory.ThKR
end GlobalTheory.ThK.Dbl
