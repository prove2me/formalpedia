-- Prove2me | solution 1 for PositivityTheory.RgBcC.cxData_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:09:53.416485+00:00
-- url     : https://prove2.me/submissions/fadbb7f6-8b8f-49c5-8f75-f27f4b5277f6

import Definitions.hex_5d.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_KronConjTranspose
import Definitions.hex_42.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_LefRho
import Definitions.hex_47.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_CxDataOf
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_21.hex_30.Thm_P2M_PositivityTheory_RgBcC_S0__f_40cc192701b0
import Theorems.hex_4d.hex_c2.Thm_P2M_PositivityTheory_RgBcC_S0__f_e48034afc512
import Theorems.hex_c4.hex_af.Thm_P2M_PositivityTheory_RgBcC_S__f_9ed3d31dd31b
import Theorems.hex_3f.hex_aa.Thm_P2M_PositivityTheory_RgBcC_S__f_aaebb1383db6
import Theorems.hex_35.hex_4a.Thm_P2M_PositivityTheory_RgBcC_T__f_30e20a2b55d1
import Theorems.hex_21.hex_eb.Thm_P2M_PositivityTheory_RgBcC_T__f_7c54902c2466
import Theorems.hex_a6.hex_36.Thm_P2M_PositivityTheory_RgBcC__Fr_f_1ddeab40815a
import Theorems.hex_fe.hex_cc.Thm_P2M_PositivityTheory_RgBcC__T_f_954f77c489a8
import Theorems.hex_d5.hex_59.Thm_P2M_PositivityTheory_RgBcC____f_87861a0e9047
import Theorems.hex_85.hex_f5.Thm_P2M_PositivityTheory_RgBcC____f_fbd910fc0469
import Theorems.hex_9a.hex_0b.Thm_P2M_PositivityTheory_RgBcC__sq_f_7953796d7214
import Theorems.hex_15.hex_84.Thm_P2M_PositivityTheory_RgBcC_fr__f_a6bc004804bc
import Theorems.hex_1a.hex_19.Thm_P2M_PositivityTheory_RgBcC_fr__f_d0de2ae849c9
import Theorems.hex_0d.hex_45.Thm_PositivityTheory_RgBcC_S0sq_f
import Theorems.hex_ed.hex_5c.Thm_PositivityTheory_RgBcC_Sder_f
import Theorems.hex_3c.hex_5f.Thm_PositivityTheory_RgBcC_Ssmooth_f
import Theorems.hex_6b.hex_04.Thm_PositivityTheory_RgBcC_TK_f
import Theorems.hex_8e.hex_7b.Thm_PositivityTheory_RgBcC_Tiso_f
import Theorems.hex_64.hex_9a.Thm_PositivityTheory_RgBcC_Tsq_f
import Theorems.hex_43.hex_c0.Thm_PositivityTheory_RgBcC_car
import Theorems.hex_45.hex_22.Thm_PositivityTheory_RgBcC_car_f
import Theorems.hex_35.hex_ff.Thm_PositivityTheory_RgBcC_char_f
import Theorems.hex_0a.hex_56.Thm_PositivityTheory_RgBcC_mul_f
import Theorems.hex_d9.hex_ca.Thm_PositivityTheory_RgBcC_one_f
import Theorems.hex_f4.hex_0d.Thm_PositivityTheory_RgBcC_smooth_f
import Theorems.hex_2e.hex_9c.Thm_PositivityTheory_RgBcC_sym_one_eq_one
import Theorems.hex_82.hex_de.Thm_PositivityTheory_RgBcC_sym_zero_comm_frame_matrix
import Theorems.hex_bb.hex_cf.Thm_PositivityTheory_RgBcC_time_comm_sym_zero_matrix


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped Kronecker ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.RgBcC
theorem _root_.solution (hCP : CfPair) (hM : MtLaws) (hG : GamMul) (hB : Car) (hC : GamCre) (hScal : GamScal) (hN : Number)
    (hRL : RmLaws) (hRC : RmChar) (hA : Avg) (hF : MatrixFrechetDerivativeAtZeroLaws) (hS : SwapLaws)
    (hTD : ∀ (n : ℕ) (lam : Fin n → ℤ), lefT n lam * (∑ p, lefε n lam (hb p) * fderiv ℝ (lefFr n lam) 1 (hb p)) =
      -((∑ p, lefε n lam (hb p) * fderiv ℝ (lefFr n lam) 1 (hb p)) * lefT n lam))
    (hEig : ∀ (n : ℕ) (lam : Fin n → ℤ), Antitone lam → ∀ w : EV n lam,
      IsEig (infOf lam) fun x => lefFr n lam x⁻¹ (lefS n lam 0 w))
    {n : ℕ} (lam : Fin n → ℤ) (hlam : Antitone lam) :
    CxData lam (lefE n lam) (lefFr n lam) (lefε n lam) (lefι n lam) (lefS n lam) (lefΓ n lam) (lefT n lam) := by
  have hQ : IsUnit (sqQ lam) := (hA n lam).1
  exact
    { smooth := smooth_f hF
      one := one_f hQ hF
      mul := mul_f hQ hF
      onK := fun k => rfl
      car := car_f hQ hB hCP
      frι := frι_f hQ hC hM
      frε := frε_f hQ hC hM
      Γsq := Γsq_f hQ hG
      Γε := Γε_f hQ hG hC
      Γι := Γι_f hQ hG hC
      ΓFr := fun x _ => ΓFr_f hQ hG x
      ΓT := ΓT_f hQ hG
      Tsq := Tsq_f hQ hS
      Tiso := Tiso_f hQ hA hS
      TK := TK_f hQ hS
      Tε := Tε_f hQ hS
      Tι := Tι_f hQ hS
      TD := hTD n lam
      Ssmooth := Ssmooth_f hScal
      S1 := sym_one_eq_one hQ hG
      Sε := Sε_f hQ hG hC
      Sder := Sder_f hQ hScal hN
      SΓ := SΓ_f hQ hG
      S0sq := S0sq_f hQ hG
      S0Γ := S0Γ_f hQ hG
      sym_zero_comm_frame := fun x _ => sym_zero_comm_frame_matrix hQ hG x
      time_comm_sym_zero := time_comm_sym_zero_matrix hQ hG
      S0θ := S0θ_f hQ hS hG
      eig := hEig n lam hlam
      char := char_f hQ hG hScal hS hRL hRC hlam }
end PositivityTheory.RgBcC
