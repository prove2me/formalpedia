-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.W4.mem_Zc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:58:16.860597+00:00
-- url     : https://prove2.me/submissions/54475195-0b6f-4a9f-8859-7d5136b30527

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Definitions.hex_5c.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairOperatorCommute
import Definitions.hex_ef.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMatrixTransferConjTransposeCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_a7.hex_a4.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_cbi
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci
import Theorems.hex_7d.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_pb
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.W4
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.Fr4
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.W4
theorem _root_.solution {L : LevelData A r} {st : Start A} (h : AHyp L st) {z : A} (hz : ∀ g ∈ siteOps L, Commute g z) :
    z ∈ Zc L := by
  rw [StarSubalgebra.mem_centralizer_iff]
  intro g hg
  refine ⟨(hz g hg).eq, ?_⟩
  have hp : ∀ l, Commute (L.p l) z := fun l => hz _ (by simp [siteOps])
  have hpb : ∀ l, Commute (L.pb l) z := fun l => hz _ (by simp [siteOps])
  have hc : ∀ l, Commute (L.c l) z := fun l => hz _ (by simp [siteOps])
  have hci : ∀ l, Commute (L.ci l) z := fun l => hz _ (by simp [siteOps])
  have hcb : ∀ l, Commute (L.cb l) z := fun l => hz _ (by simp [siteOps])
  have hcbi : ∀ l, Commute (L.cbi l) z := fun l => hz _ (by simp [siteOps])
  simp only [siteOps, Set.mem_union, Set.mem_range] at hg
  rcases hg with ((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩
  · rw [h.star_p]
    exact (hpb l).neg_left.eq
  · have e : star (L.pb l) = -L.p l := by
      rw [← neg_neg (L.pb l), ← h.star_p l, star_neg, star_star]
    rw [e]
    exact (hp l).neg_left.eq
  · rw [h.star_c]
    exact (hcb l).eq
  · rw [h.star_ci]
    exact (hcbi l).eq
  · have e : star (L.cb l) = L.c l := by rw [← h.star_c l, star_star]
    rw [e]
    exact (hc l).eq
  · have e : star (L.cbi l) = L.ci l := by rw [← h.star_ci l, star_star]
    rw [e]
    exact (hci l).eq
end Formalism.FourierDecayAlt.P.TLA.W4
