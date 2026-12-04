-- Prove2me | solution 1 for Kyprianou.Ch07.chapterSevenMainResultsV6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T05:53:30.262482+00:00
-- url     : https://prove2.me/submissions/efeab9de-3687-41cd-b783-c6bf92c638f1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b1.hex_9f.Thm_Kyprianou_Ch07_driftingOscillatingIntegralTrichotomy
import Theorems.hex_8e.hex_7c.Thm_Kyprianou_Ch07_driftingOscillatingLevyMeasureCriterionV2
import Theorems.hex_53.hex_e6.Thm_Kyprianou_Ch07_portStoneFourierTransienceCriterion
import Theorems.hex_01.hex_9c.Thm_Kyprianou_Ch07_pathwiseTransienceRecurrenceCharacterisation
import Theorems.hex_ec.hex_20.Thm_Kyprianou_Ch07_cramerExponentialRuinAsymptotic
import Theorems.hex_ae.hex_a4.Thm_Kyprianou_Ch07_quintupleFirstPassageLaw
import Theorems.hex_37.hex_f1.Thm_Kyprianou_Ch07_vigonAscendingLadderJumpTail
import Theorems.hex_80.hex_74.Thm_Kyprianou_Ch07_spectrallyPositiveAscendingLadderJumpTailV2
import Theorems.hex_c7.hex_51.Thm_Kyprianou_Ch07_upwardCreepingLadderDrift
import Theorems.hex_18.hex_8a.Thm_Kyprianou_Ch07_upwardCreepingLevyTripletCriterionV2
import Theorems.hex_24.hex_08.Thm_Kyprianou_Ch07_pointHittingFourierCriterion
import Theorems.hex_bc.hex_d7.Thm_Kyprianou_Ch07_regularlyVaryingConvolutionTails
import Theorems.hex_64.hex_02.Thm_Kyprianou_Ch07_kestenBoundSubexponentialConvolution
import Theorems.hex_ff.hex_29.Thm_Kyprianou_Ch07_infinitelyDivisibleRegularlyVaryingTail
import Theorems.hex_35.hex_6d.Thm_Kyprianou_Ch07_heavyTailRuinAsymptoticAllParts
import Theorems.hex_50.hex_9b.Thm_Kyprianou_Ch07_exercise7_1SupremumMomentsAllPartsV2
import Theorems.hex_1c.hex_79.Thm_Kyprianou_Ch07_exercise7_2StrongLawAllParts
import Theorems.hex_7a.hex_65.Thm_Kyprianou_Ch07_exercise7_3SpectrallyNegativeWienerHopfAllParts
import Theorems.hex_65.hex_e5.Thm_Kyprianou_Ch07_exercise7_4StablePassageAllParts
import Theorems.hex_5b.hex_d1.Thm_Kyprianou_Ch07_exercise7_5BivariateAscendingLadderJumpMeasureV3
import Theorems.hex_dc.hex_e9.Thm_Kyprianou_Ch07_exercise7_6CreepingHittingAllParts
import Theorems.hex_9f.hex_d2.Thm_Kyprianou_Ch07_exercise7_7RogozinTwoSidedExitAllPartsV2
import Mathlib
import Definitions.hex_a3.hex_8a.Def_Kyprianou_Ch07_certificate_result_7_1
import Definitions.hex_d2.hex_fb.Def_Kyprianou_Ch07_certificate_result_7_2_v2
import Definitions.hex_77.hex_5e.Def_Kyprianou_Ch07_certificate_result_7_4
import Definitions.hex_30.hex_b1.Def_Kyprianou_Ch07_certificate_result_7_5
import Definitions.hex_76.hex_8e.Def_Kyprianou_Ch07_certificate_result_7_6
import Definitions.hex_0a.hex_3a.Def_Kyprianou_Ch07_certificate_result_7_7
import Definitions.hex_ba.hex_71.Def_Kyprianou_Ch07_certificate_result_7_8
import Definitions.hex_6c.hex_de.Def_Kyprianou_Ch07_certificate_result_7_9_v2
import Definitions.hex_c1.hex_f6.Def_Kyprianou_Ch07_certificate_result_7_10
import Definitions.hex_25.hex_f4.Def_Kyprianou_Ch07_certificate_result_7_11_v2
import Definitions.hex_fe.hex_94.Def_Kyprianou_Ch07_certificate_result_7_12
import Definitions.hex_10.hex_f1.Def_Kyprianou_Ch07_certificate_result_7_13
import Definitions.hex_36.hex_c0.Def_Kyprianou_Ch07_certificate_result_7_14
import Definitions.hex_58.hex_43.Def_Kyprianou_Ch07_certificate_result_7_15
import Definitions.hex_9e.hex_7c.Def_Kyprianou_Ch07_certificate_result_7_16
import Definitions.hex_b5.hex_9c.Def_Kyprianou_Ch07_certificate_exercise_7_1_v2
import Definitions.hex_17.hex_95.Def_Kyprianou_Ch07_certificate_exercise_7_2
import Definitions.hex_19.hex_cd.Def_Kyprianou_Ch07_certificate_exercise_7_3
import Definitions.hex_00.hex_10.Def_Kyprianou_Ch07_certificate_exercise_7_4
import Definitions.hex_4c.hex_c9.Def_Kyprianou_Ch07_certificate_exercise_7_5_v3
import Definitions.hex_30.hex_01.Def_Kyprianou_Ch07_certificate_exercise_7_6
import Definitions.hex_2f.hex_76.Def_Kyprianou_Ch07_certificate_exercise_7_7_v2
set_option autoImplicit false

open Kyprianou.Ch07

theorem solution :
  certificate_result_7_1 ∧
  certificate_result_7_2_v2 ∧
  certificate_result_7_4 ∧
  certificate_result_7_5 ∧
  certificate_result_7_6 ∧
  certificate_result_7_7 ∧
  certificate_result_7_8 ∧
  certificate_result_7_9_v2 ∧
  certificate_result_7_10 ∧
  certificate_result_7_11_v2 ∧
  certificate_result_7_12 ∧
  certificate_result_7_13 ∧
  certificate_result_7_14 ∧
  certificate_result_7_15 ∧
  certificate_result_7_16 ∧
  certificate_exercise_7_1_v2 ∧
  certificate_exercise_7_2 ∧
  certificate_exercise_7_3 ∧
  certificate_exercise_7_4 ∧
  certificate_exercise_7_5_v3 ∧
  certificate_exercise_7_6 ∧
  certificate_exercise_7_7_v2 := by
  exact ⟨Kyprianou.Ch07.driftingOscillatingIntegralTrichotomy,
    Kyprianou.Ch07.driftingOscillatingLevyMeasureCriterionV2,
    Kyprianou.Ch07.portStoneFourierTransienceCriterion,
    Kyprianou.Ch07.pathwiseTransienceRecurrenceCharacterisation,
    Kyprianou.Ch07.cramerExponentialRuinAsymptotic,
    Kyprianou.Ch07.quintupleFirstPassageLaw,
    Kyprianou.Ch07.vigonAscendingLadderJumpTail,
    Kyprianou.Ch07.spectrallyPositiveAscendingLadderJumpTailV2,
    Kyprianou.Ch07.upwardCreepingLadderDrift,
    Kyprianou.Ch07.upwardCreepingLevyTripletCriterionV2,
    Kyprianou.Ch07.pointHittingFourierCriterion,
    Kyprianou.Ch07.regularlyVaryingConvolutionTails,
    Kyprianou.Ch07.kestenBoundSubexponentialConvolution,
    Kyprianou.Ch07.infinitelyDivisibleRegularlyVaryingTail,
    Kyprianou.Ch07.heavyTailRuinAsymptoticAllParts,
    Kyprianou.Ch07.exercise7_1SupremumMomentsAllPartsV2,
    Kyprianou.Ch07.exercise7_2StrongLawAllParts,
    Kyprianou.Ch07.exercise7_3SpectrallyNegativeWienerHopfAllParts,
    Kyprianou.Ch07.exercise7_4StablePassageAllParts,
    Kyprianou.Ch07.exercise7_5BivariateAscendingLadderJumpMeasureV3,
    Kyprianou.Ch07.exercise7_6CreepingHittingAllParts,
    Kyprianou.Ch07.exercise7_7RogozinTwoSidedExitAllPartsV2⟩

