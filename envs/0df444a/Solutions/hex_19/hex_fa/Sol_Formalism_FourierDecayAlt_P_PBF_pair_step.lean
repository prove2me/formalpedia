-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.pair_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:03:09.62916+00:00
-- url     : https://prove2.me/submissions/ec3aa128-5249-430d-8bfd-d945ad7be3db

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_1f.hex_d0.Thm_Formalism_FourierDecayAlt_P_PBF_blockMulVec_liftM
import Theorems.hex_8f.hex_9e.Thm_Formalism_FourierDecayAlt_P_PBF_act_insert_symplectic_zero
import Theorems.hex_19.hex_76.Thm_Formalism_FourierDecayAlt_P_PBF_act_insert_symplectic_one
import Theorems.hex_da.hex_56.Thm_Formalism_FourierDecayAlt_P_PBF_cons_comp_cast
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_a4.hex_50.Thm_Formalism_FourierDecayAlt_P_PBF_polyAction_mul
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
variable {V : Type} [AddCommGroup V] [Module ℂ V] {n : ℕ}
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution {m : ℕ} (β : V → V → ℂ) (hβ : ∀ v v', β (-v) v' = -β v v') (h : m + 1 = n + 1)
    (M : SlopeTestRemainingChoices (Fin n) (Q.Pr V)) (X : Ix (Fin (n + 1)) → V) (X' : Ix (Fin (m + 1)) → V) :
    ∑ z, β (actP (ins (0 : Fin (n + 1)) (YangianSpanCharacter.T.J (SlopeTestRemainingChoices (Fin (n + 1)) (Q.Pr V))) * liftM M) X z)
        (X' (z ∘ Fin.cast h)) =
      ∑ e, β (actP M (fun e' => X (Fin.cons 1 e')) e)
          ((fun e' => X' (Fin.cons 0 e')) (e ∘ Fin.cast (Nat.succ_injective h))) -
        ∑ e, β (actP M (fun e' => X (Fin.cons 0 e')) e)
          ((fun e' => X' (Fin.cons 1 e')) (e ∘ Fin.cast (Nat.succ_injective h))) := by
  rw [polyAction_mul, sum_ix_succ, Fin.sum_univ_two]
  simp only [act_insert_symplectic_zero, act_insert_symplectic_one, blockMulVec_liftM, cons_comp_cast, hβ, Finset.sum_neg_distrib]
  ring
end Formalism.FourierDecayAlt.P.PBF
