-- Prove2me | solution 2 for GlobalTheory.Adopt.away_from_places_bound
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:59:57.31762+00:00
-- url     : https://prove2.me/submissions/6c054a3a-8806-420c-90cf-682d3a1aea29

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayFromPlacesBound
import Theorems.hex_9c.hex_ac.Thm_GlobalTheory_SumSize_Model_awayK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SumSize GlobalTheory.RowClaim
theorem _root_.solution : GlobalTheory.FunPr.Hypotheses₂ → AwayK := by
  first
  | exact (fun hh1 => GlobalTheory.SumSize.Model.awayK)
  | (intros; exact (fun hh1 => GlobalTheory.SumSize.Model.awayK))
  | (apply GlobalTheory.SumSize.Model.awayK <;> first | assumption | infer_instance)
