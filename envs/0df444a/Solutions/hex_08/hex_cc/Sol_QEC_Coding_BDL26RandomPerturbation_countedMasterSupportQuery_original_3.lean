-- Prove2me | solution 3 for QEC.Coding.BDL26RandomPerturbation.countedMasterSupportQuery_original
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:00:20.619907+00:00
-- url     : https://prove2.me/submissions/7be9435a-656d-4b54-be72-e418724a3767

import Definitions.hex_6b.hex_40.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_JointExecution
import Definitions.hex_7f.hex_d2.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_ActualExecutionCost
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Definitions.hex_93.hex_20.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_CountedCostMeasurability
set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.BDL26RandomPerturbation
open BDL26FiniteTannerSquare
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory
open scoped ENNReal
attribute [local instance] QEC.Coding.BDL26RandomPerturbation.countedLabelListMeasurable
attribute [local instance] QEC.Coding.BDL26RandomPerturbation.countedLabelListSingleton
theorem solution (P : TannerSquarePresentation)
    (J : Vertex P → Space) (r : ℝ) (e : Event P J r) :
    countedMasterSupportQuery P (eventToMaster P J r e) = supportListQuery P J r e := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold countedMasterSupportQuery; try unfold eventToMaster; try unfold supportListQuery; first | rfl | ring | abel | norm_num | simp_all | grind)
