-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.LL_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:12:27.88981+00:00
-- url     : https://prove2.me/submissions/ab440eaa-bdb6-4ec2-8ae3-1f3e9c48be2e

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_48.hex_5d.Thm_Formalism_FourierDecayAlt_P_Qx7_smooth_ev
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c5.hex_52.Thm_Formalism_FourierDecayAlt_P_Qx2_smooth_zero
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
variable (β : ℂ) (n : ℤ) (l : Fin r)
variable {β n l}
namespace Formalism.FourierDecayAlt.P.Qx7
theorem _root_.solution {i : Fin (r + 1)} {D : Set (Mx k r)} {T : (Mx k r → E) → Mx k r → E} (hT : Qx2.LL k r i D T)
    {L : List (Term k r E)} (hL : AllP (SmoothLev k r i D) L) (c : Fin r → ℂ) {g : Mx k r}
    (hg : g ∈ Glev k r i ∩ D) : T (fun x => ev β n l L c x) g = ev β n l (opQ T L) c g := by
  induction L with
  | nil =>
    have h := hT.lin (fun _ => 0) (fun _ => 0) 1 Qx2.smooth_zero Qx2.smooth_zero g hg
    simp only [smul_zero, add_zero, one_smul] at h
    simpa [opQ] using h
  | cons t L ih =>
    have hL' : AllP (SmoothLev k r i D) L := fun t' ht' => hL t' (by simp [ht'])
    have e : (fun x => ev β n l (t :: L) c x) =
        fun y => ev β n l L c y + (t.co * mu β n t.s t.s' (c l)) • t.Ψ y := by
      funext y; rw [ev_cons, add_comm]
    rw [e, hT.lin _ _ _ (smooth_ev hL' c) (hL t (by simp)) g hg, ih hL']
    simp only [opQ, List.map_cons, ev_cons]
    rw [add_comm]
end Formalism.FourierDecayAlt.P.Qx7
