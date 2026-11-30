-- Prove2me | solution 1 for QEC.Coding.ProbabilisticConstruction.Resampling.VariableRelabeling.output_conjugacy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-09T19:49:00.569702+00:00
-- url     : https://prove2.me/submissions/aec78280-625d-485d-b769-b7cd98f8ab6b

import Definitions.hex_8e.hex_e8.Def_QEC_Coding_ProbabilisticConstruction_Resampling_Termination
import Definitions.hex_3a.hex_53.Def_QEC_Coding_ProbabilisticConstruction_Resampling_TableProbability
import Definitions.hex_50.hex_96.Def_QEC_Coding_ProbabilisticConstruction_Resampling_VariableRelabeling
import Theorems.hex_ae.hex_57.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_VariableRelabeling_assignment_conjugacy
import Theorems.hex_dc.hex_81.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_VariableRelabeling_counters_conjugacy
import Theorems.hex_cb.hex_db.Thm_QEC_Coding_ProbabilisticConstruction_Resampling_VariableRelabeling_haltTime_conjugacy

set_option autoImplicit false
noncomputable section
open QEC QEC.Coding QEC.Coding.ProbabilisticConstruction QEC.Coding.ProbabilisticConstruction.Resampling QEC.Coding.ProbabilisticConstruction.Resampling.VariableRelabeling
open MeasureTheory ProbabilityTheory
open scoped Classical BigOperators ENNReal
variable {V A D I X : Type*}
variable [Fintype V] [DecidableEq V] [Fintype A] [DecidableEq A]
variable [Fintype I] [LinearOrder I]
variable (u : A ≃ V) (U : I → Finset V) (B : ∀ i, Set (U i → X))
variable [∀ i, DecidablePred (·∈B i)]
namespace QEC.Coding.ProbabilisticConstruction.Resampling.VariableRelabeling
theorem _root_.solution (T : HTable V X) :
    output (codedSupport u U) (codedBad u U B) (encodeTable u T)=encodeAssignment u (output U B T) := by
  unfold output
  rw [haltTime_conjugacy,counters_conjugacy]
  exact assignment_conjugacy u T _
end QEC.Coding.ProbabilisticConstruction.Resampling.VariableRelabeling
