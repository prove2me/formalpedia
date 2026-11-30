-- Prove2me | solution 1 for Formalism.L2.Pj.ex_addL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:32:52.58819+00:00
-- url     : https://prove2.me/submissions/cbae8979-a996-466a-92a8-dafc8a7cf60a

import Definitions.hex_9c.hex_13.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValuedUnif
import Definitions.hex_0c.hex_6d.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtGeo
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_PtOfSInst
import Definitions.hex_d4.hex_61.Def_Formalism_LocalToGlobal_ProjectiveLattices_ComplPf
import Definitions.hex_b6.hex_3e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CoreProofs
import Definitions.hex_dd.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ValSetAlgSubset
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Theorems.hex_14.hex_40.Thm_Formalism_L2_Pj_exponent_base_weight_zero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_c0.hex_d9.Thm_Formalism_L2_Pj_ex_add
import Theorems.hex_43.hex_eb.Thm_Formalism_L2_Pj_n_wadd
import Theorems.hex_0e.hex_17.Thm_Formalism_L2_Pj_wtA_wadd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7} {T : Top D}
namespace Formalism.L2.Pj
theorem _root_.solution {j : ℕ} (wL : WeightFamilies.Wt D j) (k : ℕ) :
    ex (T.Q.Dw j) (wtA (addL (wt0 D j) wL k)) (addL (wt0 D j) wL k).n = k • ex (T.Q.Dw j) (wtA wL) wL.n := by
  induction k with
  | zero => rw [addL_zero, exponent_base_weight_zero, zero_smul]
  | succ k ih => rw [← wadd_addL, wtA_wadd, n_wadd, ex_add, ih, succ_nsmul, add_comm]
end Formalism.L2.Pj
