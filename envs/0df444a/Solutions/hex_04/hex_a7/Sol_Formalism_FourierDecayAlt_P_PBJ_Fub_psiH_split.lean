-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Fub.psiH_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:37:31.63275+00:00
-- url     : https://prove2.me/submissions/976731e5-55ac-4b08-9230-55c7057c2f0b

import Definitions.hex_5d.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostDensOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_2a.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopCellsOfParts
import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Theorems.hex_25.hex_b0.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_conj_split
import Theorems.hex_83.hex_27.Thm_Formalism_FourierDecayAlt_P_PBJ_Fub_upper_fact
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_9f.hex_85.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_conj_split
import Theorems.hex_8c.hex_67.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_cornerA_zero
import Theorems.hex_51.hex_49.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_cornerB_zero
import Theorems.hex_12.hex_be.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_psi_add
import Theorems.hex_67.hex_31.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_upper_fact
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_a8.hex_95.Thm_Formalism_FourierDecayAlt_P_Ux2_upper_iff
import Theorems.hex_71.hex_53.Thm_Formalism_FourierDecayAlt_P_Ux2_upper_uni
import Theorems.hex_c9.hex_af.Thm_Formalism_FourierDecayAlt_P_character_on_blocks
import Theorems.hex_88.hex_de.Thm_Formalism_FourierDecayAlt_P_low_weight_specialisation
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
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Fub
variable {p s : ℕ}
variable (σh : Equiv.Perm (Fin p)) (σb : Equiv.Perm (Fin s))
namespace Formalism.FourierDecayAlt.P.PBJ.Fub
theorem _root_.solution (β : ℂ) (a0 : Fin 0 → Fin (p + s) → ℂ) (b0 : Fin (p + s) → Fin 0 → ℂ)
    (e1 : (Fin 0 → Fin s → ℂ) × (Fin s → Fin 0 → ℂ)) (v : U.LW (sigQ σh σb) → ℂ) (u : G.UT (p + s) → ℂ) :
    U.psiH (s := 0) β (sigQ σh σb) ((a0, b0), (v, u)) =
      U.psiH (s := s) β σh ((Matrix.of.symm (aN σh σb v), Matrix.of.symm (bN p s u)), (v1 σh σb v, u1 p s u)) *
        U.psiH (s := 0) β σb (e1, (v2 σh σb v, u2 p s u)) := by
  unfold U.psiH
  simp only
  rw [← Dx2.SL.psi_add, conj_split, upper_fact u, Dx2.SL.cornerA_zero, Dx2.SL.cornerB_zero,
    Dx2.SL.cornerA_zero, Dx2.SL.cornerB_zero]
  have hlow := ((Formalism.FourierDecayAlt.P.low_weight_specialisation p σh (U.lowW σh (v1 σh σb v))).mpr ⟨v1 σh σb v, rfl⟩)
  have hlowb := ((Formalism.FourierDecayAlt.P.low_weight_specialisation s σb (U.lowW σb (v2 σh σb v))).mpr ⟨v2 σh σb v, rfl⟩)
  have huh : G.IsUpperUni (G.upper (u1 p s u)) := (Ux2.upper_iff _).mpr (Ux2.upper_uni _)
  have hu2 : G.IsUpperUni (G.upper (u2 p s u)) := (Ux2.upper_iff _).mpr (Ux2.upper_uni _)
  obtain ⟨cA, cB⟩ := Formalism.FourierDecayAlt.P.character_on_blocks p s (Matrix.of.symm (aN σh σb v)) (Matrix.of.symm (bN p s u))
    (U.wP σh * U.lowW σh (v1 σh σb v) * (U.wP σh)⁻¹) (G.upper (u1 p s u))
    (U.wP σb * U.lowW σb (v2 σh σb v) * (U.wP σb)⁻¹) (G.upper (u2 p s u)) hlow.2 hlowb.2 huh hu2
  rw [cA, cB]
  congr 1
  ring
end Formalism.FourierDecayAlt.P.PBJ.Fub
