-- Prove2me | solution 1 for PaddedDescent.F.Top.prog
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T04:32:49.798964+00:00
-- url     : https://prove2.me/submissions/a115b6d1-9cea-4d65-b34c-1d0731e5dbe6

/- Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0; SPDX-License-Identifier: Apache-2.0.
Source and original notices: https://github.com/anthropics/formal-math/blob/16a5ce41304fcdaea4e0be7c132e1c361dc26da5/eth/NOTICE -/
import Definitions.hex_c5.hex_ad.Def_PaddedDescent_F_Interfaces
import Definitions.hex_65.hex_bf.Def_PaddedDescent_F_NSat
import Definitions.hex_78.hex_27.Def_ToTuring_EncLemmas
import Definitions.hex_a5.hex_05.Def_SparsifyWidthK_Step
import Definitions.hex_ed.hex_33.Def_SparsifyWidthK_SetAlg
import Definitions.hex_dc.hex_ca.Def_SparsifyWidthK_Thresholds
import Definitions.hex_9b.hex_3e.Def_SparsifyWidthK_Refine
import Definitions.hex_20.hex_83.Def_SparsifyWidthK_ProgMain
import Definitions.hex_4f.hex_f8.Def_PaddedDescent_F_Top
import Theorems.hex_7e.hex_91.Thm_WidthK_Refine_stRefines
import Theorems.hex_2d.hex_75.Thm_WidthK_stBetaSum
import Theorems.hex_cc.hex_4b.Thm_WidthK_stHeavyEq
import Theorems.hex_d8.hex_f6.Thm_WidthK_stLeafCard
import Theorems.hex_70.hex_38.Thm_WidthK_stLightEq
import Theorems.hex_69.hex_c3.Thm_WidthK_stNodeBound
import Theorems.hex_2c.hex_92.Thm_WidthK_stNodeRoot
import Theorems.hex_2d.hex_1f.Thm_WidthK_stNodeStep
import Theorems.hex_b0.hex_23.Thm_WidthK_stProg
import Theorems.hex_e2.hex_c2.Thm_WidthK_stSatIff
import Theorems.hex_1c.hex_46.Thm_WidthK_stThr


set_option autoImplicit false
section
open PaddedDescent PaddedDescent.F PaddedDescent.F.Top
open Finset Groundwork Groundwork.Prog
open Groundwork.Sparsify (PFml leaves rootP roundB round)
open WidthK (theta bsum leafC)
open WidthK.Prog (stepK)
open PaddedDescent.F.Mark (WfL occ nSat)
namespace PaddedDescent.F.Top
theorem _root_.solution : WidthK.StProg :=
  WidthK.stProg WidthK.stNodeRoot WidthK.stNodeStep WidthK.stNodeBound WidthK.stLeafCard WidthK.stLightEq WidthK.stHeavyEq
    WidthK.stSatIff WidthK.stThr WidthK.stBetaSum WidthK.Refine.stRefines
end PaddedDescent.F.Top
