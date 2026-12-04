-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.bordered_sum_first_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:17:29.959989+00:00
-- url     : https://prove2.me/submissions/8864f7b8-b13b-4c24-bdc6-571c689504e4

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_09.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepA
import Theorems.hex_3d.hex_3c.Thm_Formalism_FourierDecayAlt_P_Qx6_comm_aYb_bTss
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_a7.hex_8d.Thm_Formalism_FourierDecayAlt_P_Qx6_signed_first_column_expansion_block01
import Theorems.hex_f3.hex_f9.Thm_Formalism_FourierDecayAlt_P_Ux11_Norming_eq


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
local notation "U" => uC k r l.succ Y - 1
local notation "mm" => ((mdim k r l.succ - 1 : ℕ) : ℂ)
namespace Formalism.FourierDecayAlt.P.Qx6
theorem _root_.solution :
    (∑ s : Fin (mdim k r l.succ), ∑ t : Fin (mdim k r l.succ),
      ((((-1 : ℤ) ^ ((s : ℕ) + (t : ℕ)) : ℤ) : ℂ) * xv k r z' l.succ t) •
        (mulB E l.succ (ho1 l hD) (aYb z l.succ s) *
          (bTss E l hD (U - mm) * mB E l.succ (ho1 l hD) (skip1 s) (skip1 t) U))) =
      bTss E l hD (U - mm) * -tB E l.succ (ho1 l hD) z z' Y 0 1 := by
  have e : ∀ s t, mulB E l.succ (ho1 l hD) (aYb z l.succ s) *
      (bTss E l hD (U - mm) * mB E l.succ (ho1 l hD) (skip1 s) (skip1 t) U) =
      bTss E l hD (U - mm) * (mulB E l.succ (ho1 l hD) (aYb z l.succ s) * mB E l.succ (ho1 l hD) (skip1 s) (skip1 t) U) := by
    intro s t
    rw [← mul_assoc, (comm_aYb_bTss hD z s _).eq, mul_assoc]
  rw [← signed_first_column_expansion_block01, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [e, mul_smul_comm]
end Formalism.FourierDecayAlt.P.Qx6
