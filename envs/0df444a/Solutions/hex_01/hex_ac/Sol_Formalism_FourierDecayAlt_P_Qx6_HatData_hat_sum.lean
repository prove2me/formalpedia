-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.HatData.hat_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:43:06.827105+00:00
-- url     : https://prove2.me/submissions/6deffc08-6c7c-4770-83e9-34a75f39ba66

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_bb.hex_20.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_good_sum
import Theorems.hex_db.hex_b6.Thm_Formalism_FourierDecayAlt_P_Qx2_good_sum
import Theorems.hex_cd.hex_6a.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_add
import Theorems.hex_81.hex_93.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_hat_zero
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.Qx6.HatData
variable {X : Type*} [AddCommGroup X] [Module ℂ X] {H : HatData X}
namespace Formalism.FourierDecayAlt.P.Qx6.HatData
theorem _root_.solution {ι : Type*} (s : Finset ι) {T : ι → X → X} (hT : ∀ j ∈ s, H.Good (T j)) :
    H.hat (fun x => ∑ j ∈ s, T j x) = ∑ j ∈ s, H.hat (T j) := by
  classical
  revert hT
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact hat_zero
  · intro j s hj ih hT
    have hs : ∀ i ∈ s, H.Good (T i) := fun i hi => hT i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hj]
    rw [hat_add (hT j (Finset.mem_insert_self j s)) (good_sum s hs), ih hs]
end Formalism.FourierDecayAlt.P.Qx6.HatData
