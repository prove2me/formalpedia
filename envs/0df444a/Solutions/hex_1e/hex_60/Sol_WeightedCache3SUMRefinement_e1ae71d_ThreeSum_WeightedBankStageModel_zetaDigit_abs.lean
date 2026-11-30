-- Prove2me | solution 1 for WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankStageModel.zetaDigit_abs
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-04T10:10:41.177763+00:00
-- url     : https://prove2.me/submissions/230a3c4e-069b-4bff-a5a8-4237f42d13be

import Definitions.hex_79.hex_ea.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_Cache
import Definitions.hex_ec.hex_41.Def_Submission_ThreeSum_TernaryFrozenQueryStages
import Definitions.hex_ac.hex_01.Def_Submission_ThreeSum_TernaryTransform
import Definitions.hex_46.hex_a4.Def_Submission_ThreeSum_LightTernaryMetadata
import Definitions.hex_e4.hex_78.Def_Submission_ThreeSum_LightTernaryPass
import Definitions.hex_de.hex_2a.Def_Submission_ThreeSum_LightTernaryInversePass
import Definitions.hex_82.hex_92.Def_WeightedCache3SUMRefinement_e1ae71d_Submission_Weighted_BankStageModel

set_option autoImplicit false
open WeightedCache3SUMRefinement_e1ae71d
open _root_.ThreeSum
open WeightedCache3SUMRefinement_e1ae71d.ThreeSum WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankStageModel
open ThreeSum.TernaryJointType ThreeSum.TernaryBank ThreeSum.TernaryQuery
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages
set_option maxHeartbeats 3000000
namespace WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankStageModel
theorem _root_.solution (f : Fin 3→ℤ) (B : ℤ) (hf : ∀ d, |f d|≤B) (q : Fin 3) :
    |zetaDigit f q|≤4*B := by
  have hB : 0≤B := (abs_nonneg (f 0)).trans (hf 0)
  unfold zetaDigit
  split_ifs
  · exact (hf 0).trans (by omega)
  · exact (abs_add_le _ _).trans (by linarith [hf 0,hf 1])
  · have hm : |2*f 1|≤2*B := by rw [abs_mul]; norm_num; linarith [hf 1]
    calc
      |f 0+2*f 1+f 2|≤|f 0+2*f 1|+|f 2| := abs_add_le _ _
      _≤(|f 0|+|2*f 1|)+|f 2| := add_le_add (abs_add_le _ _) le_rfl
      _≤4*B := by linarith [hf 0,hf 2]
end WeightedCache3SUMRefinement_e1ae71d.ThreeSum.WeightedBankStageModel
