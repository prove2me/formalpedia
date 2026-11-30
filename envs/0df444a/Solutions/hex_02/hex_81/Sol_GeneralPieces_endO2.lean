-- Prove2me | solution 1 for GeneralPieces.endO2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T10:45:03.576913+00:00
-- url     : https://prove2.me/submissions/f8d5d50e-ac44-41c2-8abf-99a595549258

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_43.hex_74.Def_AppRunningTimeStatement
import Definitions.hex_19.hex_24.Def_GeneralPieces_Group_Lemma
import Definitions.hex_b9.hex_ca.Def_GeneralPieces_Rec_PartB
import Definitions.hex_a2.hex_d0.Def_GeneralPieces_Rec_Seq
import Definitions.hex_1c.hex_9d.Def_GeneralPieces_Num_PartA
import Definitions.hex_b4.hex_b3.Def_GeneralPieces_Num_PartAUse
import Definitions.hex_fc.hex_1b.Def_GeneralPieces_Num_PartD
import Definitions.hex_78.hex_e3.Def_GeneralPieces_Num_TopDisplay
import Definitions.hex_34.hex_aa.Def_GeneralPieces_DefGenPieces_MayAssume
import Definitions.hex_e5.hex_9c.Def_ClauseBound_Gen_End
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_17.hex_9f.Def_GeneralPieces_Top_CaseI
import Definitions.hex_50.hex_87.Def_GeneralPieces_Top_EndM
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_e1.hex_19.Def_ClauseBound_ParityChecks_MasterOL
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_74.hex_f1.Def_ClauseBound_TopN_Arith
import Definitions.hex_57.hex_06.Def_ClauseBound_TopN_Gen
import Definitions.hex_57.hex_06.Def_ClauseBound_TopN_Gen
import Definitions.hex_d2.hex_6a.Def_ClauseBound_Alg_NeedC
import Definitions.hex_1d.hex_2f.Def_ClauseBound_Alg_Decode
import Definitions.hex_8c.hex_53.Def_ClauseBound_Alg_TopVal
import Definitions.hex_17.hex_83.Def_ClauseBound_Alg_CertTop
import Definitions.hex_4c.hex_23.Def_ClauseBound_Alg_End
import Definitions.hex_b8.hex_02.Def_ClauseBound_ParityChecks_EndOL
import Definitions.hex_ba.hex_00.Def_ClauseBound_ParityChecks_TopOL
import Definitions.hex_9a.hex_03.Def_ClauseBound_ParityChecks_CertTopOL
import Definitions.hex_75.hex_db.Def_ClauseBound_ParityChecks_CertOL
import Definitions.hex_46.hex_fa.Def_ClauseBound_ParityChecks_BudgetOL
import Definitions.hex_f3.hex_4c.Def_ClauseBound_ParityChecks_ArithOL
import Definitions.hex_7c.hex_98.Def_ClauseBound_ParityChecks_Ev
import Definitions.hex_34.hex_0f.Def_ClauseBound_ParityChecks_Count
import Definitions.hex_15.hex_08.Def_ClauseBound_ParityChecks_Shape
import Definitions.hex_49.hex_32.Def_ClauseBound_ParityChecks_Bridge
import Definitions.hex_32.hex_5e.Def_ClauseBound_ParityChecks_ChoiceByPotential
import Definitions.hex_de.hex_74.Def_ClauseBound_TopN_Budget
import Definitions.hex_9a.hex_3e.Def_ClauseBound_TopN_Walk
import Definitions.hex_25.hex_0a.Def_ClauseBound_Alg_CertTopNet
import Definitions.hex_76.hex_fb.Def_PaddedDescent_F_MarkCode
import Definitions.hex_46.hex_0a.Def_PaddedDescent_F_MarkVal
import Definitions.hex_50.hex_61.Def_PaddedDescent_F_MarkProf
import Definitions.hex_0b.hex_18.Def_PaddedDescent_F_MarkSize
import Definitions.hex_d4.hex_50.Def_PaddedDescent_F_CertMark
import Definitions.hex_a3.hex_72.Def_CountKSatRate_Tree
import Definitions.hex_b3.hex_e3.Def_CountKSatRate_Walk
import Definitions.hex_6b.hex_10.Def_CountKSatRate_Pad
import Definitions.hex_7e.hex_c0.Def_CountKSatRate_Brute
import Definitions.hex_a8.hex_ab.Def_CountKSatRate_Stack
import Definitions.hex_58.hex_79.Def_CountKSat_InOut
import Definitions.hex_f3.hex_1b.Def_GeneralPieces_ThmRunningTime
import Theorems.hex_d5.hex_f9.Thm_ClauseBound_Alg_CertTopNet_stCertValS
import Theorems.hex_4d.hex_8c.Thm_ClauseBound_ParityChecks_ArithOL_stArithO
import Theorems.hex_41.hex_a1.Thm_ClauseBound_ParityChecks_Bridge_stBridgeA
import Theorems.hex_c6.hex_ee.Thm_ClauseBound_ParityChecks_Bridge_stBridgeB
import Theorems.hex_9e.hex_0d.Thm_ClauseBound_ParityChecks_Bridge_stBridgeF
import Theorems.hex_75.hex_8e.Thm_ClauseBound_ParityChecks_BudgetOL_stBudgetO
import Theorems.hex_84.hex_52.Thm_ClauseBound_ParityChecks_CertOL_stCertCountOL
import Theorems.hex_00.hex_88.Thm_ClauseBound_ParityChecks_CertTopOL_stCertO
import Theorems.hex_84.hex_ba.Thm_ClauseBound_ParityChecks_Count_stCountOL
import Theorems.hex_a2.hex_69.Thm_ClauseBound_ParityChecks_EndOL_stEndO
import Theorems.hex_a0.hex_22.Thm_ClauseBound_ParityChecks_Ev_stEvW
import Theorems.hex_b2.hex_e6.Thm_ClauseBound_ParityChecks_Shape_stShape
import Theorems.hex_31.hex_9d.Thm_ClauseBound_ParityChecks_TopOL_stCorrectO
import Theorems.hex_54.hex_c4.Thm_ClauseBound_ParityChecks_stepTwo
import Theorems.hex_5f.hex_54.Thm_ClauseBound_TopN_stParN
import Theorems.hex_91.hex_18.Thm_ClauseBound_TopN_stWalkCount
import Theorems.hex_68.hex_f2.Thm_CountKSatRate_stBruteC
import Theorems.hex_a0.hex_e1.Thm_CountKSatRate_stPaddedW
import Theorems.hex_50.hex_8f.Thm_CountKSatRate_stRoundS
import Theorems.hex_10.hex_6f.Thm_CountKSatRate_stRoundSEnd
import Theorems.hex_6b.hex_83.Thm_CountKSatRate_stStateLen
import Theorems.hex_b7.hex_66.Thm_CountKSatRate_stTreeK
import Theorems.hex_12.hex_72.Thm_CountKSatRate_stWalkS
import Theorems.hex_e5.hex_5f.Thm_CountKSat_stCntToN
import Theorems.hex_43.hex_97.Thm_CountKSat_stDecU
import Theorems.hex_f8.hex_0d.Thm_GeneralPieces_Top_stValS2
import Theorems.hex_cc.hex_2e.Thm_Groundwork_PolyT_all
import Theorems.hex_27.hex_bf.Thm_PaddedDescent_F_Mark_Prof_stProfSum
import Theorems.hex_11.hex_f3.Thm_PaddedDescent_F_Mark_Val_stMarkPresents
import Theorems.hex_53.hex_34.Thm_PaddedDescent_F_Mark_Val_stMarkVal
import Theorems.hex_fa.hex_85.Thm_PaddedDescent_F_certAdm
import Theorems.hex_df.hex_b9.Thm_PaddedDescent_F_certMark
import Theorems.hex_3d.hex_28.Thm_PaddedDescent_F_certRebalG
import Theorems.hex_8e.hex_bf.Thm_PaddedDescent_F_stEncInj
import Theorems.hex_2e.hex_e3.Thm_PaddedDescent_F_stEncLen
import Theorems.hex_27.hex_78.Thm_PaddedDescent_F_stMarkSized
attribute [local fun_prop] Groundwork.PolyT.all



set_option autoImplicit false
section
section
open GeneralPieces
open Groundwork PaddedDescent.F ClauseBound.Alg ClauseBound.Gen ClauseBound.Gen.End Levels.Gen
open PaddedDescent CountKSat CountKSatRate ClauseBound.ParityChecks ClauseBound.TopN
namespace GeneralPieces
theorem _root_.solution : StEndO :=
  EndOL.stEndO stPaddedW
    (TopOL.stCorrectO
      (Count.stCountOL (Ev.stEvW (Mark.Val.stMarkVal stEncLen stEncInj) Mark.Prof.stProfSum Mark.Val.stMarkPresents stMarkSized Top.stValS2)
        Shape.stShape Bridge.stBridgeB Bridge.stBridgeA Bridge.stBridgeF stepTwo)
      BudgetOL.stBudgetO stParN (stWalkCount stTreeK stWalkS stRoundS stRoundSEnd stStateLen stCntToN stDecU) stBruteC stDecU)
    (CertTopOL.stCertO (CertOL.stCertCountOL (CertTopNet.stCertValS certRebalG) certMark certAdm)) ArithOL.stArithO
end GeneralPieces
