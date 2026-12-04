-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3.hermitian_invariant_cell_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:51:08.266367+00:00
-- url     : https://prove2.me/submissions/5bd4ea9f-89c5-49fc-acca-5181c8a39101

import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_9b.hex_24.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvOther
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_82.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResGDifferentiableAt
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Theorems.hex_c8.hex_37.Thm_Formalism_FourierDecayAlt_P_CutMP_TemperedBoundGL3_wCell_fix_wb
import Theorems.hex_40.hex_16.Thm_Formalism_FourierDecayAlt_P_B2x5_herm_UH
import Theorems.hex_f4.hex_72.Thm_Formalism_FourierDecayAlt_P_B2x7_herm_UH
import Theorems.hex_ac.hex_f3.Thm_Formalism_FourierDecayAlt_P_B2x8_herm_UH
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_d7.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBF_prod_w1_mem_unitary_Hpk
import Theorems.hex_c2.hex_d7.Thm_Formalism_FourierDecayAlt_P_Qx8_herm_UH
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_62.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_BL_herm_UH
import Theorems.hex_a8.hex_b7.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_herm_UH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
theorem _root_.solution (i : Fin (r + 1)) {c : Fin r → ℂ} (hc : c ∈ OmX r) {z : Fin (2 * r + k + 1) → ℂ}
    (hz : inWb k r z) (x : Mx k r) (v : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) ((wCell k r i c * x) *ᵥ v) z = herm (Hpk k r) (x *ᵥ v) z := by
  rw [← Matrix.mulVec_mulVec]
  conv_lhs => rw [← wCell_fix_wb i c hz]
  exact Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_UH (Formalism.FourierDecayAlt.P.PBF.prod_w1_mem_unitary_Hpk c hc _) _ _
end Formalism.FourierDecayAlt.P.CutMP.TemperedBoundGL3
