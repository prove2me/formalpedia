-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.skip_last_basis_eq_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:28:45.291934+00:00
-- url     : https://prove2.me/submissions/ba1ed0e1-8539-4575-97db-95d39b93a7a7

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_20.hex_90.Thm_Formalism_FourierDecayAlt_P_Qx6_val_bE
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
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
variable {k r : ℕ}
variable (k) {r : ℕ} (l : Fin r)
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution : skip1 (es0 k l) = bE (e0 k l) (v0 k l) ∘ Fin.cast (by rw [mdim_eq]; rfl) := by
  funext j
  apply Fin.ext
  rw [Function.comp_apply, val_bE, Fin.coe_cast]
  have hj : j.val < mdim k r l.succ + 1 := by
    have h1 := j.isLt
    have h2 := mdim_eq k l
    omega
  have hlt : j.val < (es0 k l).val := by
    show j.val < mdim k r l.succ + 1
    exact hj
  simp only [skip1, if_pos hlt]
end Formalism.FourierDecayAlt.P.Qx6
