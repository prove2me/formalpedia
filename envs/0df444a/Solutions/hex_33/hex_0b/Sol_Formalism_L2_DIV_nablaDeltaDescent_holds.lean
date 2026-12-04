-- Prove2me | solution 1 for Formalism.L2.DIV.nablaDeltaDescent_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T20:49:37.301903+00:00
-- url     : https://prove2.me/submissions/dd6a0343-cc52-41ae-b98f-f96cd5707a49

import Definitions.hex_d0.hex_a0.Def_Formalism_LocalToGlobal_Columns_CoefModX
import Definitions.hex_69.hex_ca.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_FkPderivBlockEmbNe
import Definitions.hex_01.hex_1b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_NablaIndependenceHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Definitions.hex_71.hex_9f.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_BaseCh
import Theorems.hex_06.hex_1c.Thm_Formalism_L2_DIV_nabDelDescent_of
import Theorems.hex_6d.hex_fc.Thm_Formalism_L2_DIV_nabDelBaseChange_of
import Theorems.hex_f2.hex_e2.Thm_GlobalTheory_TestLat_nabIndep_and_delIndep
import Theorems.hex_4b.hex_17.Thm_Formalism_L2_DIV_delIndep
import Theorems.hex_bd.hex_74.Thm_Formalism_L2_DIV_nabDelLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
theorem solution : NabDelDescent := by
  intros
  apply Formalism.L2.DIV.nabDelDescent_of
  · apply Formalism.L2.DIV.nabDelBaseChange_of
    · exact (GlobalTheory.TestLat.nabIndep_and_delIndep).1
    · exact Formalism.L2.DIV.delIndep
    · exact Formalism.L2.DIV.nabDelLoc
