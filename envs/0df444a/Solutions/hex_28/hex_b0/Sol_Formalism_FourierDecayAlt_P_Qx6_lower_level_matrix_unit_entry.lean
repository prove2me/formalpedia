-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.lower_level_matrix_unit_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T10:15:53.398841+00:00
-- url     : https://prove2.me/submissions/c1ef5487-0f96-4908-bdb1-006c2472583c

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_61.hex_22.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_hpk_es
import Theorems.hex_c7.hex_07.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_herm_bvec
import Theorems.hex_7c.hex_1b.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_mulVec_bvec
import Theorems.hex_a6.hex_1a.Thm_Formalism_FourierDecayAlt_P_Qx6_cell_es_fix
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_93.hex_5b.Thm_Formalism_FourierDecayAlt_P_Qx2_herm_uh
import Theorems.hex_8f.hex_77.Thm_Formalism_FourierDecayAlt_Q_TInvW_herm_uh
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
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (l : Fin r) {g₁ : Mx k r} (hg₁ : g₁ ∈ Glev k r l.succ) (p : Fin (2 * r + k + 1)) :
    g₁ (eI k r l) p = if p = eI k r l then 1 else 0 := by
  rw [← cell_mulVec_bvec g₁ (eI k r l) p, ← cell_hpk_es l (g₁ *ᵥ bvec p), ← cell_herm_bvec (g₁ *ᵥ bvec p) (esI k r l), ← cell_es_fix l hg₁, Qx2.herm_uh hg₁.1,
    cell_herm_bvec, cell_hpk_es l]
  simp [bvec, Pi.single_apply, eq_comm]
end Formalism.FourierDecayAlt.P.Qx6
