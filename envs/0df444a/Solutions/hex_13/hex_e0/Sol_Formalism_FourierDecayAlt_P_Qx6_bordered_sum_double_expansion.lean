-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx6.bordered_sum_double_expansion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:27:58.276396+00:00
-- url     : https://prove2.me/submissions/c27a60d2-cbcc-4f21-b553-0c03dcebd5f7

import Definitions.hex_e5.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMRad
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_df.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianInvariantCellAction
import Definitions.hex_09.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHatJDCapRGrpMStepA
import Theorems.hex_5f.hex_cd.Thm_Formalism_FourierDecayAlt_P_Qx6_reidx4
import Theorems.hex_ad.hex_2f.Thm_Formalism_FourierDecayAlt_P_Qx6_double_skip_composition
import Theorems.hex_56.hex_eb.Thm_Formalism_FourierDecayAlt_P_Qx6_coef_id
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_cb.hex_49.Thm_Formalism_FourierDecayAlt_P_QuantumMinorCommutation_skip_one_eq_succAbove
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_e3.hex_ff.Thm_Formalism_FourierDecayAlt_P_Qx6_signed_double_expansion_block11
import Theorems.hex_6e.hex_77.Thm_Formalism_FourierDecayAlt_P_Qx6_skip_one_eq_succAbove
import Theorems.hex_31.hex_79.Thm_Formalism_FourierDecayAlt_P_Qx6_skip_two_comp_skip_one
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_2a.hex_78.Thm_PI_QnCovHatW_skip_one_eq_succAbove
import Theorems.hex_26.hex_3c.Thm_PI_QnZeroLevelWork_skip_one_eq_succAbove
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_1d.hex_27.Thm_PI_UnitaryGroupMassFormula_QmBorderES_skip_one_eq_succAbove
import Theorems.hex_83.hex_85.Thm_PI_UnitaryGroupMassFormula_QmBorderFull_skip_one_eq_succAbove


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
    (∑ s : Fin (mdim k r l.succ), ∑ t : Fin (mdim k r l.succ), ∑ w : Fin (mdim k r l.succ - 1),
      ∑ x : Fin (mdim k r l.succ - 1),
        (((((-1 : ℤ) ^ ((s : ℕ) + (t : ℕ)) : ℤ) : ℂ) * xv k r z' l.succ t) *
          ((((-1 : ℤ) ^ ((w : ℕ) + (x : ℕ)) : ℤ)) : ℂ) * xbv k r z' l.succ (skip1 s w)) •
          (mulB E l.succ (ho1 l hD) (aYb z l.succ s) * (mulB E l.succ (ho1 l hD) (aY z l.succ (skip1 t x)) *
            mB E l.succ (ho1 l hD) (skip1 s ∘ skip1 w) (skip1 t ∘ skip1 x) U))) =
      tB E l.succ (ho1 l hD) z z' Y 1 1 := by
  have key := reidx4 (n := 2 * (r - l.succ.val) + k) (fun W W' X X' =>
    ((((sg2 W W' * sg2 X X' : ℤ) : ℂ) * (xv k r z' l.succ X' * xbv k r z' l.succ W')) •
      (mulB E l.succ (ho1 l hD) (aYb z l.succ W) * (mulB E l.succ (ho1 l hD) (aY z l.succ X) *
        mB E l.succ (ho1 l hD) (skip2 (min W W') (max W W')) (skip2 (min X X') (max X X')) U))))
  have h11 := signed_double_expansion_block11 (E := E) (ho1 l hD) z z' Y (L := l.succ)
  rw [← neg_neg (tB E l.succ (ho1 l hD) z z' Y 1 1), ← h11]
  erw [key]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← neg_smul]
  have hr' : skip1 s ∘ skip1 w = skip2 (min s (s.succAbove w)) (max s (s.succAbove w)) := by
    have h0 := double_skip_composition (n := mdim k r l.succ) (t := 2 * (r - l.succ.val) + k) id s w
    funext j
    have h1 := congrFun h0 j
    have h2 := congrFun (skip_one_eq_succAbove (t := 2 * (r - l.succ.val) + k) s) (skip1 w j)
    exact h2.trans h1.symm
  have hc' : skip1 t ∘ skip1 x = skip2 (min (t.succAbove x) t) (max (t.succAbove x) t) := by
    have h0 := skip_two_comp_skip_one (n := mdim k r l.succ) (t := 2 * (r - l.succ.val) + k) id t x
    funext j
    have h1 := congrFun h0 j
    have h2 := congrFun (skip_one_eq_succAbove (t := 2 * (r - l.succ.val) + k) t) (skip1 x j)
    exact h2.trans h1.symm
  have es : skip1 s w = s.succAbove w := congrFun (skip_one_eq_succAbove (t := 2 * (r - l.succ.val) + k) s) w
  have et : skip1 t x = t.succAbove x := congrFun (skip_one_eq_succAbove (t := 2 * (r - l.succ.val) + k) t) x
  rw [hr', hc', es, et]
  congr 1
  exact coef_id (n := 2 * (r - l.succ.val) + k) s t w x _ _
end Formalism.FourierDecayAlt.P.Qx6
