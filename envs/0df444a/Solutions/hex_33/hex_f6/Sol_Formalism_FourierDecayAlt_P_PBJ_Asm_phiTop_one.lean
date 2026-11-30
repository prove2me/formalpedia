-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBJ.Asm.phiTop_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:20:30.201901+00:00
-- url     : https://prove2.me/submissions/c01ccc50-04aa-4d7a-a7f9-7313f38f3e54

import Definitions.hex_fb.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FubiniHeadLastPart
import Definitions.hex_e3.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivativeBoundInBanachSpace
import Definitions.hex_f9.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BudgetTopConvergence
import Definitions.hex_c9.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InnerAveragingInputOfSliceData
import Definitions.hex_85.hex_a2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AveragingVanishes
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_a6.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensityOfParts
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_5b.hex_17.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_b_cc
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_86.hex_95.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cc
import Theorems.hex_e1.hex_f0.Thm_Formalism_FourierDecayAlt_P_S3x7_border_cl
import Theorems.hex_9f.hex_a9.Thm_Formalism_FourierDecayAlt_P_S3x7_border_lc
import Theorems.hex_9a.hex_eb.Thm_Formalism_FourierDecayAlt_P_S3x7_border_ll
import Theorems.hex_22.hex_8e.Thm_Formalism_FourierDecayAlt_P_level_z_affine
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
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_cl
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_lc
attribute [local simp] Formalism.FourierDecayAlt.P.S3x7.border_ll
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBJ Formalism.FourierDecayAlt.P.PBJ.Asm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
namespace Formalism.FourierDecayAlt.P.PBJ.Asm
theorem _root_.solution (β : ℂ) (σ : Equiv.Perm (Fin 1)) (d : Fin 1 → ℂ) (Φ : G.Mat 1 → V) :
    U.PhiTop (p := 1) (s := 0) β σ d Φ (fun x => x.elim0) = Φ (fun _ _ => d 0) := by
  have : IsEmpty (U.LW σ) := ⟨fun q => by
    obtain ⟨⟨a, b⟩, h, _⟩ := q
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha; subst hb; exact lt_irrefl _ h⟩
  have : IsEmpty (G.UT 1) := ⟨fun q => by
    obtain ⟨⟨a, b⟩, h⟩ := q
    have ha : a = 0 := Subsingleton.elim _ _
    have hb : b = 0 := Subsingleton.elim _ _
    subst ha; subst hb; exact lt_irrefl _ h⟩
  have hs : Subsingleton (U.XiH 1 0 σ) := by unfold U.XiH; infer_instance
  have hvol : (volume : Measure (U.XiH 1 0 σ)) Set.univ = 1 := by
    unfold U.XiH
    rw [Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod, Measure.volume_eq_prod,
      Measure.volume_eq_prod, ← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod]
    simp [MeasureTheory.volume_pi, Measure.pi_univ]
  let η0 : U.XiH 1 0 σ := ((fun i => i.elim0, fun _ j => j.elim0), (fun q => isEmptyElim q, fun q => isEmptyElim q))
  unfold U.PhiTop U.muXiH
  have hf : (fun η : U.XiH 1 0 σ => U.psiH β σ η • Φ (U.ZjH σ d η (fun x => x.elim0))) =
      fun _ => U.psiH β σ η0 • Φ (U.ZjH σ d η0 (fun x => x.elim0)) := funext fun η => by rw [Subsingleton.elim η η0]
  rw [hf, integral_const]
  simp only [Measure.real, hvol, ENNReal.toReal_one, one_smul]
  have hpsi : U.psiH β σ η0 = 1 := by simp [U.psiH, U.subS, U.supS, U.cornerA, U.cornerB, G.psi]
  simp only [hpsi, one_smul]
  congr 1
  funext i j
  have hi : i = Fin.castAdd 0 0 := Fin.ext (by have := i.isLt; simp)
  have hj : j = Fin.castAdd 0 0 := Fin.ext (by have := j.isLt; simp)
  subst hi; subst hj
  have hσ : σ = 1 := Subsingleton.elim _ _
  subst hσ
  rw [U.ZjH, Formalism.FourierDecayAlt.P.level_z_affine, Dx2.SL.b_cc]
  simp [U.headH, U.lowW, G.upper, U.wP, Matrix.mul_apply, G.strictUpper]
end Formalism.FourierDecayAlt.P.PBJ.Asm
