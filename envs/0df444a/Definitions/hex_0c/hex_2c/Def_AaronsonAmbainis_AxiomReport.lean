-- Prove2me | Definitions.hex_0c.hex_2c.Def_AaronsonAmbainis_AxiomReport
-- name    : AaronsonAmbainis_AxiomReport
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-06T23:33:13.978971+00:00
-- url     : https://prove2.me/theorems/0c2cb946-b2e7-4165-9522-622f532170b7
-- title:
--   Axiom Report
-- statement:
--   Definitions and structural lemmas for Axiom Report, from David Turturean / physical-superintelligence; see upstream NOTICE for AI disclosure and mathematical attributions's pinned Aaronson–Ambainis development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/physical-superintelligence/aaronson-ambainis/blob/2a6ceaef872ae993708950f951989134084b851a/AaronsonAmbainis/AxiomReport.lean

import Definitions.hex_45.hex_21.Def_AaronsonAmbainis_Main
import Definitions.hex_cf.hex_67.Def_AaronsonAmbainis_Chain
import Definitions.hex_8f.hex_a2.Def_AaronsonAmbainis_MainTheorem
import Definitions.hex_27.hex_99.Def_AaronsonAmbainis_DetTheorem
import Definitions.hex_46.hex_5f.Def_AaronsonAmbainis_DetBij_Main
import Definitions.hex_61.hex_84.Def_AaronsonAmbainis_DetBij_Bijection
import Definitions.hex_98.hex_e6.Def_AaronsonAmbainis_DetLow_Corollary
import Definitions.hex_e8.hex_c3.Def_AaronsonAmbainis_TwoSided_Main
import Definitions.hex_c4.hex_9c.Def_AaronsonAmbainis_Level_Main
import Definitions.hex_50.hex_8d.Def_AaronsonAmbainis_Average_Main
import Definitions.hex_33.hex_3d.Def_AaronsonAmbainis_Row_Main
import Definitions.hex_87.hex_63.Def_AaronsonAmbainis_Row_DisjointBlocks
import Definitions.hex_d9.hex_a5.Def_AaronsonAmbainis_Pack_Main
import Definitions.hex_34.hex_7a.Def_AaronsonAmbainis_Dual_Main
import Definitions.hex_ce.hex_3a.Def_AaronsonAmbainis_Dual_Sanity
import Definitions.hex_eb.hex_07.Def_AaronsonAmbainis_Bridge_Fourier
import Definitions.hex_0b.hex_d3.Def_AaronsonAmbainis_Bridge_Transport
import Definitions.hex_00.hex_ba.Def_AaronsonAmbainis_Bridge_ZeroOne
import Definitions.hex_00.hex_cb.Def_AaronsonAmbainis_Bridge_PrintedRow
import Definitions.hex_9b.hex_f3.Def_AaronsonAmbainis_Bridge_PrintedAA
import Definitions.hex_a5.hex_8b.Def_AaronsonAmbainis_Bridge_Capstone
import Theorems.hex_95.hex_e7.Thm_AaronsonAmbainis_DetBij_detInequality_of_lowest
import Theorems.hex_3b.hex_cf.Thm_AaronsonAmbainis_DetLow_lowestBound
import Theorems.hex_23.hex_f7.Thm_AaronsonAmbainis_DetLow_lowestUnit
import Theorems.hex_8c.hex_fe.Thm_AaronsonAmbainis_influence_of_meanIncrement
import Theorems.hex_31.hex_90.Thm_AaronsonAmbainis_integratedAllPairs_of_allPairs
import Theorems.hex_f0.hex_57.Thm_AaronsonAmbainis_mainTheorem_of_influence
import Theorems.hex_14.hex_61.Thm_AaronsonAmbainis_meanIncrement_of_thirdMoment
import Theorems.hex_6e.hex_e5.Thm_AaronsonAmbainis_rowBoundPM_of_packing
import Theorems.hex_f3.hex_1f.Thm_AaronsonAmbainis_sensitivity_of_block
import Theorems.hex_19.hex_f4.Thm_AaronsonAmbainis_thirdMoment_of_integratedAllPairs

set_option autoImplicit true
open AaronsonAmbainis
example : LowestUnit := DetLow.lowestUnit
example : LowestBound := DetLow.lowestBound
example : LowestUnit → LowestBound → DetInequality :=
  DetBij.detInequality_of_lowest
example : AllPairsInequality → InfluenceBound :=
  fun hAllPairs => influence_of_meanIncrement (meanIncrement_of_thirdMoment
    (thirdMoment_of_integratedAllPairs (integratedAllPairs_of_allPairs hAllPairs)))
example : AllPairsInequality → BlockInequality → PackingBound → MainTheorem :=
  fun hAllPairs hBlock hPacking =>
    mainTheorem_of_influence
      (influence_of_meanIncrement (meanIncrement_of_thirdMoment
        (thirdMoment_of_integratedAllPairs (integratedAllPairs_of_allPairs hAllPairs))))
      (sensitivity_of_block hBlock) (rowBoundPM_of_packing hPacking)


