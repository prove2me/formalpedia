-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.comm_aYb_bTss
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:02:19.146894+00:00
-- url     : https://prove2.me/submissions/1e19d313-2f80-435d-83f1-1ac305bac347

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_09.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepA
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_1d.hex_b0.Thm_Formalism_FourierDecayAlt_P_Qx6_Pb_mulB_of
import Theorems.hex_bd.hex_e2.Thm_Formalism_FourierDecayAlt_P_Qx6_pbOp_const
import Theorems.hex_3a.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx6_sf_aYb
import Theorems.hex_43.hex_ca.Thm_PI_UnitaryCorollaryDerivatives_DjC_sub_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx6
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {l : Fin r} {D : Set (Mx k r)}
  (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ) (Y : ℂ)
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution (s : Fin (mdim k r l.succ)) (v : ℂ) :
    Commute (mulB E l.succ (ho1 l hD) (aYb z l.succ s)) (bTss E l hD v) := by
  have := Pb_mulB_of (E := E) (ho1 l hD) l (sf_aYb z s) 0 (fun c hc g => by
    rw [zero_mul]
    exact pbOp_const l _ c)
  rw [zero_smul, add_zero] at this
  unfold bTss
  exact ((Commute.one_right _).smul_right v).sub_right this.symm
end Formalism.FourierDecayAlt.P.Qx6
