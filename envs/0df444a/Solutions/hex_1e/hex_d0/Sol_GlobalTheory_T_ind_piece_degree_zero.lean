-- Prove2me | solution 1 for GlobalTheory.T.ind_piece_degree_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:33:02.127644+00:00
-- url     : https://prove2.me/submissions/217dfd5b-3cae-4d54-8e10-891e52213da0

import Definitions.hex_3e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLevelRowsEqDimensionAllStatement
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_03.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SummandFunctionalBound
import Definitions.hex_84.hex_8c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_BaseLevelRowsEqDimension
import Definitions.hex_c7.hex_07.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_BaseLevelRowsEqDimensionStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_fa.hex_8f.Thm_GlobalTheory_Fc_Ind_base_level_rows_eq_dimension_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (O : Obj D) (c : ℝ) (b : _root_.GlobalTheory.Fc.Ind.PointSummands D O c), _root_.GlobalTheory.Fc.Ind.summandDegreeZero D O c b := by
  first | exact @_root_.GlobalTheory.Fc.Ind.base_level_rows_eq_dimension_alt | exact _root_.GlobalTheory.Fc.Ind.base_level_rows_eq_dimension_alt | (intros; apply _root_.GlobalTheory.Fc.Ind.base_level_rows_eq_dimension_alt <;> assumption)
end _root_.GlobalTheory.T
