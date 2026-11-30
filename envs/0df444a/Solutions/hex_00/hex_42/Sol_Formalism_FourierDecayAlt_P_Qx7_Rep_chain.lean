-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.Rep.chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:56:35.473305+00:00
-- url     : https://prove2.me/submissions/12069de6-fae0-4680-85e9-bdab27aa1311

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_37.hex_a1.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_add
import Theorems.hex_6a.hex_49.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pp
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
import Theorems.hex_a7.hex_a4.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_cbi
import Theorems.hex_ff.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_add
import Theorems.hex_af.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_qq
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_79.hex_f1.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_ll
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_9b.hex_ba.Thm_Formalism_FourierDecayAlt_P_Qx2_ll_tL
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



set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.Qx7
namespace Rep
theorem _root_.solution {β : ℂ} {n : ℤ} {l : Fin r} {D : Set (Mx k r)} (hD : IsOpen D) (z z' : Fin (2 * r + k + 1) → ℂ)
    (Y : ℂ) {Φ : Fn k r E} {L : List (Term k r E)} (h : Rep β n l (Glev k r l.succ ∩ D) Φ L)
    (hL : AllP (SmoothLev k r l.succ D) L) :
    Rep β n l (Glev k r l.succ ∩ D) (oMul (TLs k l Y) (oMul (QL k r z z' l.succ Y) (TL k l Y)) 0 0 Φ)
      (capelliCorner11OnTermSums β n (tL k r z z' l.succ Y) Y L) := by
  have e : oMul (TLs k l Y) (oMul (QL k r z z' l.succ Y) (TL k l Y)) 0 0 Φ =
      crd (fun f => Y • f - pbOp l f)
        (grp (tL k r z z' l.succ Y 0 0) (crd (fun f => Y • f + pOp l f) Φ) +
          grp (tL k r z z' l.succ Y 0 1) (crd (ciOp l) Φ)) +
      crd (cbiOp l)
        (grp (tL k r z z' l.succ Y 1 0) (crd (fun f => Y • f + pOp l f) Φ) +
          grp (tL k r z z' l.succ Y 1 1) (crd (ciOp l) Φ)) := by
    simp only [oMul, Fin.sum_univ_two]
    rfl
  rw [e]
  have ll := fun a b => Qx2.ll_tL (E := E) (i := l.succ) hD z z' Y a b
  exact ((((h.pp Y).qq (ll 0 0) (hL.sc _)).add (h.ci.qq (ll 0 1) hL.shS)).pb Y).add
    ((((h.pp Y).qq (ll 1 0) (hL.sc _)).add (h.ci.qq (ll 1 1) hL.shS)).cbi)
end Rep
end Formalism.FourierDecayAlt.P.Qx7
