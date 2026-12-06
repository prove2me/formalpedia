-- Prove2me | solution 1 for GlobalTheory.T.theta_cube_relation_integral_formalGroup_biadditive
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:11:59.88423+00:00
-- url     : https://prove2.me/submissions/ec335f61-1bff-478e-ae5b-a875dc08f344

import Mathlib
import Definitions.hex_56.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaCubeRelationIntegralFormalGroupBiadditive
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaCubeRelationIntegralFormalGroupBiadditiveStatement
import Theorems.hex_43.hex_eb.Thm_Formalism_MainNotions_Ext_CutA_theorem_of_cube_of_addition_formulas
import Theorems.hex_f0.hex_0b.Thm_Formalism_MainNotions_Ext_addInt_holds
import Theorems.hex_b2.hex_cc.Thm_Formalism_MainNotions_Ext_beBiadd_of_cube
import Theorems.hex_d2.hex_09.Thm_GlobalTheory_EvenTheta_IsLat_dense_compl
import Theorems.hex_b2.hex_c7.Thm_GlobalTheory_EvenTheta_IsLat_differentiable
import Theorems.hex_e1.hex_5e.Thm_GlobalTheory_EvenTheta_IsLat_differentiable_sqTh
import Theorems.hex_6a.hex_7c.Thm_GlobalTheory_EvenTheta_IsLat_sg_eq_zero
import Theorems.hex_31.hex_13.Thm_GlobalTheory_EvenTheta_IsLat_sqTh_eq
import Theorems.hex_99.hex_a0.Thm_GlobalTheory_EvenTheta_IsLat_sqTh_sub
import Theorems.hex_eb.hex_fb.Thm_GlobalTheory_EvenTheta_Param_sqTh_atU
import Theorems.hex_36.hex_0d.Thm_GlobalTheory_FrobStick_AtData_atData
import Theorems.hex_9b.hex_d2.Thm_GlobalTheory_FrobStick_sgStar_atU
import Theorems.hex_9c.hex_f9.Thm_GlobalTheory_SerTransport_atU_eq
import Theorems.hex_a5.hex_68.Thm_GlobalTheory_SerTransport_const_l
import Theorems.hex_81.hex_83.Thm_GlobalTheory_SigmaAdd_lg_pt
import Theorems.hex_31.hex_9c.Thm_GlobalTheory_SigmaAdd_sigmaAdditionFormula_padicTransfer_of_algebraicTaylor
import Theorems.hex_d1.hex_7a.Thm_GlobalTheory_SigmaAdd_subst_atU
import Theorems.hex_5d.hex_67.Thm_GlobalTheory_SigmaAdd_subst_gap
import Theorems.hex_9b.hex_08.Thm_GlobalTheory_SigmaAdd_subst_inv
import Theorems.hex_53.hex_37.Thm_GlobalTheory_SigmaAdd_tay_add
import Theorems.hex_fb.hex_0e.Thm_GlobalTheory_SigmaAdd_tay_mul
import Theorems.hex_88.hex_9f.Thm_GlobalTheory_SigmaAdd_tay_scale
import Theorems.hex_7e.hex_78.Thm_GlobalTheory_T_det_column_operations_model_parameter
import Theorems.hex_91.hex_a5.Thm_GlobalTheory_T_frobeniusStickelbergerDeterminantDefect_on_line
import Theorems.hex_35.hex_d3.Thm_GlobalTheory_T_frobeniusStickelberger_defect_padic_of_complex
import Theorems.hex_31.hex_f3.Thm_GlobalTheory_T_frobeniusStickelberger_defect_subst_formal_group_log
import Theorems.hex_5b.hex_4a.Thm_GlobalTheory_T_frobeniusStickelberger_taylor_defect_eq_zero
import Theorems.hex_66.hex_39.Thm_GlobalTheory_T_frobenius_stickelberger_sigmaStar_det_complex
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_T_genus_one_datum_model_lattice_algebraic_data
import Theorems.hex_6a.hex_a9.Thm_GlobalTheory_T_model_parameter_series_deriv_transport
import Theorems.hex_cd.hex_d1.Thm_GlobalTheory_T_mvPowerSeries_fin_three_eq_zero_of_subst_lines
import Theorems.hex_f9.hex_42.Thm_GlobalTheory_T_sigmaStarCube_wpDeriv_model_parameter_series
import Theorems.hex_8c.hex_6d.Thm_GlobalTheory_T_sigmaStar_cube_columns_model_parameter_series
import Theorems.hex_80.hex_01.Thm_GlobalTheory_mvPowerSeries_three_eq_zero_of_subst_lines
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.FrobStick
open PowerSeries
theorem frobenius_stickelberger_padic_determinant_formula : ∀ D : D7, Formalism.MainNotions.Ext.CutA.PAdicFrobeniusStickelberger D := by
  intro D p _ cc δ g hA
  obtain ⟨hq, hL, h2, h3, hσ, v, hv, hw⟩ := GlobalTheory.T.genus_one_datum_model_lattice_algebraic_data D p cc δ g hA
  have ok : g.Ok := hA.2.2.2.2
  obtain ⟨hAa, hBa, hS, hAv, hBv⟩ := GlobalTheory.T.sigmaStar_cube_columns_model_parameter_series p g hq hL h2 h3 hσ v hv hw
  obtain ⟨hCa, hCv⟩ := GlobalTheory.T.sigmaStarCube_wpDeriv_model_parameter_series GlobalTheory.T.model_parameter_series_deriv_transport p g hq hL h2 h3 hσ v hv hw
  have hF : ∀ j, AlgEnt (![colA g.abelian₂, colB g.abelian₂ v, colC g.abelian₂ v] j) := by
    intro j; fin_cases j
    exacts [hAa, hBa, hCa]
  have h6 := GlobalTheory.T.frobeniusStickelberger_defect_padic_of_complex p g.lam _ (sgStar g.abelian₂) hF hσ (GlobalTheory.T.frobeniusStickelberger_taylor_defect_eq_zero GlobalTheory.T.mvPowerSeries_fin_three_eq_zero_of_subst_lines GlobalTheory.T.frobeniusStickelbergerDeterminantDefect_on_line GlobalTheory.T.frobenius_stickelberger_sigmaStar_det_complex g.abelian₂ hL v hv)
  obtain ⟨c0, c1, c2, c3, h7⟩ := GlobalTheory.T.frobeniusStickelberger_defect_subst_formal_group_log p g ok
  have h8 := h7 ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) _ _ h6
  have e : ∀ F : ℂ → ℂ, (PowerSeries.subst (C ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * g.l) (GL3Theta.ser1 g.lam F) : PowerSeries ℂ_[p]) = g.atU F :=
    fun F => (GlobalTheory.SerTransport.atU_eq g F).symm
  simp only [e, hS] at h8
  have hw0 : PowerSeries.constantCoeff g.wq = 1 := by
    have h := congrArg PowerSeries.constantCoeff hq
    simpa using h
  refine GlobalTheory.T.det_column_operations_model_parameter p (ePhi1 g.lam g.abelian₂ g.C g.wq) g.wq ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) g.C.r g.W.a₁ g.W.a₃ _ _ _ _ (Units.ne_zero _) hw0 c0 c1 c2 c3 ?_
  rw [← h8]
  congr 1
  ext i j
  fin_cases j <;> simp [hAv, hBv, hCv]
end GlobalTheory.FrobStick
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.pAdicFrobeniusStickelberger_of_d7_datum : ∀ D : D7, Formalism.MainNotions.Ext.CutA.PAdicFrobeniusStickelberger D := by
  first | exact @GlobalTheory.FrobStick.frobenius_stickelberger_padic_determinant_formula | exact GlobalTheory.FrobStick.frobenius_stickelberger_padic_determinant_formula | (intros; apply GlobalTheory.FrobStick.frobenius_stickelberger_padic_determinant_formula <;> assumption)
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.SigmaAdd
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem const_subst {τ : Type} {a : MvPowerSeries τ ℂ_[p]} (ha : MvPowerSeries.constantCoeff a = 0)
    {f : PowerSeries ℂ_[p]} (hf : constantCoeff f = 0) :
    MvPowerSeries.constantCoeff (subst a f : MvPowerSeries τ ℂ_[p]) = 0 := by
  obtain ⟨f', rfl⟩ := X_dvd_iff.2 hf
  have hs := HasSubst.of_constantCoeff_zero ha
  rw [subst_mul hs, subst_X hs, map_mul, ha, zero_mul]
end GlobalTheory.SigmaAdd
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.SigmaAdd
open PowerSeries
theorem add_entire {Λ : AddSubgroup ℂ} (h : IsLat Λ) {v : ℂ} (hv : v ∉ Λ) (z w : ℂ) :
    sgStar Λ (z + w) * sgStar Λ (z - w) =
      sgStar Λ z * sgStar Λ z * sqTh Λ v w - sgStar Λ w * sgStar Λ w * sqTh Λ v z := by
  have h1 := (h.differentiable_sqTh v).continuous
  have h3 := h.differentiable.continuous
  refine congrFun (Continuous.ext_on h.dense_compl
    (f := fun z => sgStar Λ (z + w) * sgStar Λ (z - w))
    (g := fun z => sgStar Λ z * sgStar Λ z * sqTh Λ v w - sgStar Λ w * sgStar Λ w * sqTh Λ v z)
    (by fun_prop) (by fun_prop) fun z hz => ?_) z
  beta_reduce
  have h0 := (h.sg_eq_zero z).not.2 hz
  have e : sgStar Λ (z + w) * sgStar Λ (z - w) = sgStar Λ z ^ 2 * sqTh Λ z w := by
    rw [sqTh]; field_simp
  rw [e, h.sqTh_sub hz hv w, h.sqTh_eq hv hz]
  ring
end GlobalTheory.SigmaAdd
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.SigmaAdd
open PowerSeries
theorem gap_taylor {Λ : AddSubgroup ℂ} (h : IsLat Λ) {v : ℂ} (hv : v ∉ Λ) :
    (gap (PowerSeries.mk (coef1 (sgStar Λ))) (PowerSeries.mk (coef1 (sqTh Λ v)))
      (MvPowerSeries.X 0) (MvPowerSeries.X 1) : MvPowerSeries (Fin 3) ℂ) = 0 := by
  refine GlobalTheory.mvPowerSeries_three_eq_zero_of_subst_lines ℂ _ fun t => ?_
  have hb : MvPowerSeries.HasSubst (fun i => (C (t i) * X : PowerSeries ℂ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      rw [map_mul]; exact mul_eq_zero_of_right _ (PowerSeries.constantCoeff_X (R := ℂ))
  have hs := h.differentiable
  have hT := h.differentiable_sqTh v
  refine (subst_gap _ _ hb).trans ?_
  have key : (subst (C (t 0 + t 1) * X : PowerSeries ℂ) (PowerSeries.mk (coef1 (sgStar Λ))) : PowerSeries ℂ) *
      subst (C (t 0 - t 1) * X : PowerSeries ℂ) (PowerSeries.mk (coef1 (sgStar Λ))) +
      subst (C (t 1) * X : PowerSeries ℂ) (PowerSeries.mk (coef1 (sgStar Λ))) *
        subst (C (t 1) * X : PowerSeries ℂ) (PowerSeries.mk (coef1 (sgStar Λ))) *
        subst (C (t 0) * X : PowerSeries ℂ) (PowerSeries.mk (coef1 (sqTh Λ v))) =
      subst (C (t 0) * X : PowerSeries ℂ) (PowerSeries.mk (coef1 (sgStar Λ))) *
        subst (C (t 0) * X : PowerSeries ℂ) (PowerSeries.mk (coef1 (sgStar Λ))) *
        subst (C (t 1) * X : PowerSeries ℂ) (PowerSeries.mk (coef1 (sqTh Λ v))) := by
    simp only [tay_scale hs, tay_scale hT]
    rw [← tay_mul (by fun_prop) (by fun_prop), ← tay_mul (by fun_prop) (by fun_prop),
      ← tay_mul (by fun_prop) (by fun_prop), ← tay_mul (by fun_prop) (by fun_prop),
      ← tay_mul (by fun_prop) (by fun_prop), ← tay_add (by fun_prop) (by fun_prop)]
    congr 2
    funext z
    rw [add_mul, sub_mul, add_entire h hv]
    ring
  rw [map_add, map_sub, add_mul, sub_mul] at key
  unfold gap
  linear_combination key
end GlobalTheory.SigmaAdd
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
namespace GlobalTheory.SigmaAdd
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
theorem sigma_add_param : ∀ D : D7, Formalism.MainNotions.Ext.CutA.PAdicSigmaAdditionFormula D := by
  intro D p _ cc δ g hA
  obtain ⟨hq, hL, h2, h3, hσ, v, hv, hw⟩ := GlobalTheory.FrobStick.AtData.atData D p cc δ g hA
  have hok : g.Ok := hA.2.2.2.2
  obtain ⟨aT, eT⟩ := Param.sqTh_atU p g hq hL h2 h3 hσ v hv hw
  have eS := GlobalTheory.FrobStick.sgStar_atU g hL hσ
  have hgap := sigmaAdditionFormula_padicTransfer_of_algebraicTaylor g.lam hσ aT (gap_taylor hL hv)
  set ε : ℂ_[p] := ((g.C.u⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) with hε
  have hX : ∀ i : Fin 2, MvPowerSeries.constantCoeff (GL3Theta.Xv i : MvPowerSeries (Fin 2) ℂ_[p]) = 0 :=
    fun i => MvPowerSeries.constantCoeff_X i
  have hl : ∀ i : Fin 2, MvPowerSeries.constantCoeff (g.lg (GL3Theta.Xv i) : MvPowerSeries (Fin 2) ℂ_[p]) = 0 :=
    fun i => const_subst (hX i) (GlobalTheory.SerTransport.const_l g)
  have hb : MvPowerSeries.HasSubst (![MvPowerSeries.C ε * g.lg (GL3Theta.Xv 0), MvPowerSeries.C ε * g.lg (GL3Theta.Xv 1), 0] :
      Fin 3 → MvPowerSeries (Fin 2) ℂ_[p]) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      fin_cases i <;> simp [hl]
  have k := subst_gap (GL3Theta.ser1 g.lam (sgStar g.abelian₂)) (GL3Theta.ser1 g.lam (sqTh g.abelian₂ v)) hb
  rw [hgap, ← MvPowerSeries.coe_substAlgHom hb, map_zero] at k
  have hp0 : MvPowerSeries.constantCoeff
      (g.lg (GL3Theta.Xv 0) + g.lg (GL3Theta.Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := by simp [hl]
  have hm0 : MvPowerSeries.constantCoeff
      (g.lg (GL3Theta.Xv 0) - g.lg (GL3Theta.Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) = 0 := by simp [hl]
  have hp : MvPowerSeries.constantCoeff (g.add (GL3Theta.Xv 0) (GL3Theta.Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) = 0 :=
    const_subst hp0 hok.2.2.1
  have hm : MvPowerSeries.constantCoeff (g.sub (GL3Theta.Xv 0) (GL3Theta.Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) = 0 :=
    const_subst hm0 hok.2.2.1
  have kp := subst_atU g hp (sgStar g.abelian₂)
  have km := subst_atU g hm (sgStar g.abelian₂)
  rw [show g.lg (g.add (GL3Theta.Xv 0) (GL3Theta.Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) = _ from lg_pt g hok hp0] at kp
  rw [show g.lg (g.sub (GL3Theta.Xv 0) (GL3Theta.Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) = _ from lg_pt g hok hm0] at km
  simp only [gap, Matrix.cons_val_zero, Matrix.cons_val_one, ← mul_add, ← mul_sub] at k
  rw [← kp, ← km, ← subst_atU g (hX 0), ← subst_atU g (hX 0), ← subst_atU g (hX 1), ← subst_atU g (hX 1),
    eS, eT] at k
  have sS : ∀ a : MvPowerSeries (Fin 2) ℂ_[p], MvPowerSeries.constantCoeff a = 0 →
      (subst a (C ε * X * ePhi1 g.lam g.abelian₂ g.C g.wq) : MvPowerSeries (Fin 2) ℂ_[p]) =
        MvPowerSeries.C ε * a * subst a (ePhi1 g.lam g.abelian₂ g.C g.wq) := fun a ha => by
    have hs := HasSubst.of_constantCoeff_zero ha
    rw [subst_mul hs, subst_mul hs, subst_X hs, subst_C]
  have hwq : constantCoeff g.wq ≠ 0 := by
    have e := congrArg constantCoeff (show g.wq = _ from hq)
    simp only [map_add, map_mul, map_pow, map_one, constantCoeff_X] at e
    rw [e]
    simp
  have sT : ∀ a : MvPowerSeries (Fin 2) ℂ_[p], MvPowerSeries.constantCoeff a = 0 →
      (subst a (ePhi1 g.lam g.abelian₂ g.C g.wq ^ 2 * lineSer g.wq⁻¹ (xAt g v)) : MvPowerSeries (Fin 2) ℂ_[p]) =
        subst a (ePhi1 g.lam g.abelian₂ g.C g.wq) ^ 2 *
          ((subst a g.wq : MvPowerSeries (Fin 2) ℂ_[p])⁻¹ - MvPowerSeries.C (xAt g v) * a ^ 2) := fun a ha => by
    have hs := HasSubst.of_constantCoeff_zero ha
    rw [lineSer, subst_mul hs, subst_pow hs, subst_sub hs, subst_mul hs, subst_pow hs, subst_X hs, subst_C,
      subst_inv ha hwq]
  rw [sS _ hp, sS _ hm, sS _ (hX 0), sS _ (hX 1), sT _ (hX 0), sT _ (hX 1)] at k
  have hne : (MvPowerSeries.C ε : MvPowerSeries (Fin 2) ℂ_[p]) ^ 2 ≠ 0 := by
    refine pow_ne_zero 2 fun h => Units.ne_zero g.C.u⁻¹ ?_
    have e := congrArg MvPowerSeries.constantCoeff h
    rwa [MvPowerSeries.constantCoeff_C, map_zero] at e
  apply mul_left_cancel₀ hne
  linear_combination -k
end GlobalTheory.SigmaAdd
end
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.sigmaStar_addition_formula_padic_modelParameter : ∀ D : D7, Formalism.MainNotions.Ext.CutA.PAdicSigmaAdditionFormula D := by
  first | exact @GlobalTheory.SigmaAdd.sigma_add_param | exact GlobalTheory.SigmaAdd.sigma_add_param | (intros; apply GlobalTheory.SigmaAdd.sigma_add_param <;> assumption)
end
section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
namespace GlobalTheory.ThetaCube
theorem cube_addInt_beBiadd : ∀ D : D7, GL3Theta.cube D ∧ GL3Theta.addInt D ∧ GL3Theta.beBiadd D := by
  intro D
  have hc : GL3Theta.cube D := Formalism.MainNotions.Ext.CutA.theorem_of_cube_of_addition_formulas D (GlobalTheory.T.sigmaStar_addition_formula_padic_modelParameter D) (GlobalTheory.T.pAdicFrobeniusStickelberger_of_d7_datum D)
  exact ⟨hc, Formalism.MainNotions.Ext.addInt_holds D, Formalism.MainNotions.Ext.beBiadd_of_cube D hc⟩
end GlobalTheory.ThetaCube
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
set_option maxHeartbeats 1000000
theorem solution : ∀ D : D7, GL3Theta.cube D ∧ GL3Theta.addInt D ∧ GL3Theta.beBiadd D := by
  first | exact @GlobalTheory.ThetaCube.cube_addInt_beBiadd | exact GlobalTheory.ThetaCube.cube_addInt_beBiadd | (intros; apply GlobalTheory.ThetaCube.cube_addInt_beBiadd <;> assumption)
