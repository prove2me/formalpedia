-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.evalS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:10:54.330351+00:00
-- url     : https://prove2.me/submissions/27a74556-9f93-40c5-8753-054936f22ac5

import Definitions.hex_70.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainRecursionFromSingleDescent
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_07.hex_8d.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_WRWeyl
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Theorems.hex_fc.hex_8e.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sub
import Theorems.hex_db.hex_b7.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_sum
import Theorems.hex_c4.hex_03.Thm_Formalism_FourierDecayAlt_P_Qx6_level_generators_gl_relations
import Theorems.hex_95.hex_fb.Thm_P2M_Formalism_FourierDecayAlt_P_Qx6_borderS__e5c85dd24f87
import Theorems.hex_35.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mul
import Theorems.hex_73.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sub
import Theorems.hex_e8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_sum
import Theorems.hex_d3.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx6_isBorder0
import Theorems.hex_e9.hex_1f.Thm_Formalism_FourierDecayAlt_P_Qx6_int_minor
import Theorems.hex_9a.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx6_int_sx
import Theorems.hex_a8.hex_d3.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_toJ
import Theorems.hex_5a.hex_67.Thm_Formalism_FourierDecayAlt_P_Qx6_IntQ_mulJ
import Theorems.hex_a1.hex_c1.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sub
import Theorems.hex_cf.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_intMul
import Theorems.hex_9b.hex_73.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_sum
import Theorems.hex_42.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx6_intJ_eig
import Theorems.hex_e1.hex_68.Thm_Formalism_FourierDecayAlt_P_Qx6_restricted_function_mem_left_space
import Theorems.hex_81.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx6_eig_ws
import Theorems.hex_f2.hex_3f.Thm_Formalism_FourierDecayAlt_P_Qx6_int_Tss
import Theorems.hex_63.hex_4a.Thm_Formalism_FourierDecayAlt_P_Qx6_int_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {z z' : Fin (2 * r + k + 1) → ℂ} {l : Fin r}
  {D : Set (Mx k r)}
variable (R : Rules) (hz : inWb k r z) (hz' : inWb k r z') (hD : IsDom k r z z' l.castSucc D) {J : Mx k r → E}
  (hJ : SmoothLev k r l.castSucc D J) (hl : LeftEq k r z l.castSucc D J) (hr : RightEq k r z' l.castSucc D J)
include hz hz' hl hr
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (hB : BorderS) (u : ℂ) :
    IntJ (rho E R.w l hD.1) (VLeft z l.castSucc hD.1) (J0 hD.1 hJ)
      (qminor (E0 E l.castSucc hD.1) (bS (v0 k l) (es0 k l)) (bS (v0 k l) (es0 k l)) u) (borderedMinorLastColumn E l hD.1 z z' u) := by
  rw [borderS' (e := e0 k l) hB (level_generators_gl_relations R.gl l.castSucc hD.1) (isBorder0 k l) u]
  have hJ0 := restricted_function_mem_left_space hD hJ hl
  refine IntJ.sub (((int_Tss R.w R.ep R.rt hD _).mul (int_C R.w R.ep R.q hD u)).toJ hJ0)
    (IntJ.sum _ fun w _ => IntJ.sum _ fun x _ => IntJ.intMul ?_ _)
  exact ((int_sx R.w R.ep R.rl hz hD x).mul (int_minor R.w R.ep R.q hD (skip1 w) (skip1 x) u)).mulJ
    (intJ_eig hJ0 (eig_ws R.rr hz' hD.1 hJ hr w))
end Formalism.FourierDecayAlt.P.Qx6
