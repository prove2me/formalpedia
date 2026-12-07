-- Prove2me | solution 2 for QEC.Coding.BDL26RandomPerturbation.countedMasterSupportQuery_original
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:48:49.213332+00:00
-- url     : https://prove2.me/submissions/214bb4b5-cbaf-4a0d-b2f9-c53a32701dca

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
