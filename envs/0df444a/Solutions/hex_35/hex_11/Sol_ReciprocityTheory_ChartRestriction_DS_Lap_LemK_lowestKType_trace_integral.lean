-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.lowestKType_trace_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T14:33:46.995452+00:00
-- url     : https://prove2.me/submissions/c5dda2de-7825-44d6-aacf-8e3a194c914c

import Definitions.hex_21.hex_00.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensorActionApplyDual
import Definitions.hex_40.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_IndicatorRholMem
import Definitions.hex_b2.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_SASingle
import Definitions.hex_b5.hex_6d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_Transfer
import Definitions.hex_f6.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_PropsEquivB
import Definitions.hex_19.hex_13.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_OpEqExp
import Definitions.hex_39.hex_70.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ToMKMulInv
import Definitions.hex_ec.hex_e3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_LowestKTypeVectorExists
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_7a.hex_26.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_s__single_35749a679cbf
import Theorems.hex_e0.hex_69.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_S7_op_mul__7e3bdcacc26a
import Theorems.hex_57.hex_6c.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_S7_op_one__4c551cc26830
import Theorems.hex_6d.hex_aa.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_S7_toMK_inv_mul__4f9184a765fd
import Theorems.hex_11.hex_47.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_S7_toMK_one__42e93fcaad20
import Theorems.hex_f9.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_HW_exists_log
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
import Theorems.hex_87.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TRA_Xi_single
import Theorems.hex_3d.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TRA_Xi_vanish
import Theorems.hex_20.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TRA_actM_single
import Theorems.hex_e4.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TRA_eq_zero_of_coef
import Theorems.hex_ae.hex_ef.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TRA_evZ_word
import Theorems.hex_2e.hex_84.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TRA_rWord_coef
import Theorems.hex_81.hex_4c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_sT_single
import Theorems.hex_d5.hex_03.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_transfer
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_equiv
import Theorems.hex_de.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_S7_psiM_one
import Theorems.hex_85.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_SmDerA_actM_single
import Theorems.hex_8f.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_USum_actM_single
import Theorems.hex_2d.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_exp_add_smul
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (ε : Fin n → Bool) (lam : Fin n → ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D)
    (V : Submodule ℂ D) (hσ : IsURepOn (UJset ε) σ) (hD : IsDerivedOn ε σ D E)
    (hV : IsKIrrHW ε E (lowK ε lam) V)
    (hint : ∀ a, ∃ m : ℤ, lam a - ((n : ℝ) - 1) / 2 = (m : ℝ)) (hanti : StrictAnti lam)
    (T : KType ε (lowK ε lam)) (μ : Fin n → ℤ) (ι : V ≃ₗ[ℂ] T.V) (hμ : IsMu lam μ)
    (hcoef : ∀ g : Matrix (Fin n) (Fin n) ℂ, inUJ ε g → ∀ v v' : V,
      ⟪((v' : D) : H), σ g ((v : D) : H)⟫_ℂ = ⟪ι v', PsiM T μ g (ι v)⟫_ℂ)
    (W : Submodule ℂ (KS (n := n) V)) (hW : IsKStableSub ε (sA ε E V hV.2.1) W)
    (hθ : ∀ x ∈ W, sθ V (eMM μ) (phiMM μ) (submoduleEvaluationFunctional V (ι.symm T.w)) x = 0) :
    ∀ x ∈ W, sT E V x = 0 := by
  have := hV.1
  intro x hx
  funext c
  set w0 : H := (((ι.symm T.w : V) : D) : H) with hw0
  have hsT : sT E V x c = ∑ p ∈ x.support, if p.2 = c then wordE E p.1 (x p : D) else 0 := by
    conv_lhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, Finset.sum_apply]
    refine sum_congr rfl fun p _ => ?_
    rw [show p = (p.1, p.2) from rfl, sT_single, Pi.single_apply]
    simp only [eq_comm]
  have hword : ∀ w : List (Fin n × Fin n),
      ((w.map fun p => (Matrix.single p.1 p.2 1 : Matrix (Fin n) (Fin n) ℂ)).map (actM E)).prod =
        wordE E w := fun w => by
    rw [List.map_map, wordE]; congr 2; funext p; exact TRA.actM_single E p.1 p.2
  have h1J : inUJ ε (1 : Matrix (Fin n) (Fin n) ℂ) := by
    show (1 : Matrix (Fin n) (Fin n) ℂ).conjTranspose * Jm ε * 1 = Jm ε
    simp
  refine TRA.eq_zero_of_coef hσ hD (V := V) ?_ fun g hg v' => ?_
  · rw [hsT]
    refine Submodule.sum_mem _ fun p _ => ?_
    split_ifs
    · generalize p.1 = w
      induction w with
      | nil => exact Submodule.mem_sInf.mpr fun S hS => hS.1 (x p).2
      | cons q w ih => exact Submodule.mem_sInf.mpr fun S hS => hS.2 _ _ _ (Submodule.mem_sInf.mp ih S hS)
    · exact Submodule.zero_mem _
  let e := x.support.equivFin
  have hsum : ∀ F : List (Fin n × Fin n) × Fin n → ℂ, ∑ i, F (e.symm i) = ∑ p ∈ x.support, F p :=
    fun F => by rw [Equiv.sum_comp e.symm (fun p : x.support => F p), Finset.sum_coe_sort]
  have key := transfer n ε lam T μ ⟨hanti, hint⟩ hμ _
    (fun i => (e.symm i).1.1.map fun p => (Matrix.single p.1 p.2 1 : Matrix (Fin n) (Fin n) ℂ))
    (fun i => if (e.symm i).1.2 = c then ι (x (e.symm i)) else 0) ?_ g hg
  · have h2 := congrArg (fun u => ⟪ι v', u⟫_ℂ) key
    simp only [inner_sum, inner_zero_right] at h2
    rw [hsum fun p => ⟪ι v', rWord ε (p.1.map fun q =>
      (Matrix.single q.1 q.2 1 : Matrix (Fin n) (Fin n) ℂ)) (PsiM T μ) g
        (if p.2 = c then ι (x p) else 0)⟫_ℂ] at h2
    rw [hsT, ← h2, Submodule.coe_sum, map_sum, inner_sum]
    refine sum_congr rfl fun p _ => ?_
    split_ifs
    · rw [TRA.rWord_coef hσ hD ι _ hcoef _ g hg, hword]
    · simp
  intro k z hz
  obtain ⟨X, hX, he⟩ := HW.exists_log ε k
  have he1 : NormedSpace.exp (((1 : ℝ) : ℂ) • X) = toMK k := by rw [he]; simp
  have hinv : toMK k * TRA.ei X 1 = 1 := by
    rw [← he1, TRA.ei, ← exp_add_smul]; simp
  have hki : toMK k⁻¹ = TRA.ei X 1 := by
    rw [← Matrix.mul_one (toMK k⁻¹), ← hinv, ← Matrix.mul_assoc, toMK_inv_mul', Matrix.one_mul]
  have hXi : ∀ c', TRA.Xi σ V w0 (eMM μ) (phiMM μ) (TRA.evZ μ z) c' X 1 x = 0 := fun c' =>
    TRA.Xi_vanish hσ hD hV.2.1 w0 _ _ _ c' hX W hW (fun y hy => by
      have h0 : ∀ y, TRA.Xi σ V w0 (eMM μ) (phiMM μ) (TRA.evZ μ z) c' X 0 y =
          TRA.evZ μ z (sθ V (eMM μ) (phiMM μ) (submoduleEvaluationFunctional V (ι.symm T.w)) y c') := by
        intro y
        induction y using Finsupp.induction_linear with
        | zero => simp
        | add y y' h h' => simp only [map_add, Pi.add_apply, h, h']
        | single p v =>
          have e0 : TRA.ei X 0 = 1 := by simp [TRA.ei]
          have e1 : TRA.wB (eMM μ) (phiMM μ) X 0 p.1 = wordE (eMM μ) p.1 (phiMM μ) := by
            simp [TRA.wB, TRA.cj, e0, TRA.actM_single, wordE]
          have e2 : TRA.aF σ V w0 1 v = submoduleEvaluationFunctional V (ι.symm T.w) v := by
            show ⟪w0, σ 1 _⟫_ℂ = _
            rw [hσ.1.1]; rfl
          rw [TRA.Xi_single, e0, e1, e2, show p = (p.1, p.2) from rfl, sθ_single, Pi.single_apply,
            Matrix.one_apply]
          split_ifs <;> simp [mul_comm]
      rw [h0, hθ y hy, Pi.zero_apply, map_zero]) 1 x hx
  let a : List (Fin n × Fin n) × Fin n → ℂ := fun p => ⟪T.op k T.w, ι (x p)⟫_ℂ *
    hWord (adW ε k (p.1.map fun q => (Matrix.single q.1 q.2 1 : Matrix (Fin n) (Fin n) ℂ))) (PhiP μ) z
  have hXa : ∀ c', ∑ p ∈ x.support, TRA.ei X 1 c' p.2 * a p = 0 := fun c' => by
    rw [← hXi c']
    conv_rhs => rw [← Finsupp.sum_single x, Finsupp.sum, map_sum]
    refine sum_congr rfl fun p _ => ?_
    have e1 : TRA.evZ μ z (TRA.wB (eMM μ) (phiMM μ) X 1 p.1) = hWord (adW ε k (p.1.map fun q =>
        (Matrix.single q.1 q.2 1 : Matrix (Fin n) (Fin n) ℂ))) (PhiP μ) z := by
      rw [← TRA.evZ_word μ _ z hz, adW, List.map_map, List.map_map, hki, ← he1]; rfl
    have e2 : TRA.aF σ V w0 (TRA.ei X 1) (x p) = ⟪T.op k T.w, ι (x p)⟫_ℂ := by
      have hP : PsiM T μ (toMK k⁻¹) = T.op k⁻¹ := by
        have := psiM_equiv T μ k⁻¹ 1 h1J
        rwa [toMK_one', Matrix.mul_one, Matrix.mul_one, psiM_one, op_one', mul_one, mul_one] at this
      have h3 := hcoef (toMK k⁻¹) (k⁻¹).1.2 (x p) (ι.symm T.w)
      rw [ι.apply_symm_apply, hP] at h3
      rw [← hki]
      refine h3.trans ?_
      have hu : star (T.op k) * T.op k = 1 := Unitary.star_mul_self_of_mem (T.τ k).2
      have h4 : T.op k⁻¹ = star (T.op k) := by
        rw [← one_mul (T.op k⁻¹), ← hu, mul_assoc, ← op_mul', mul_inv_cancel, op_one', mul_one]
      rw [h4, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [TRA.Xi_single, e1, e2]
    simp only [a]; ring
  rw [hsum fun p => ⟪T.op k T.w, if p.2 = c then ι (x p) else 0⟫_ℂ *
    hWord (adW ε k (p.1.map fun q => (Matrix.single q.1 q.2 1 : Matrix (Fin n) (Fin n) ℂ))) (PhiP μ) z]
  calc _ = ∑ p ∈ x.support, (toMK k * TRA.ei X 1) c p.2 * a p := sum_congr rfl fun p _ => by
        rw [hinv, Matrix.one_apply]
        by_cases h : p.2 = c
        · simp [h, a]
        · simp [h, Ne.symm h]
    _ = ∑ c', toMK k c c' * ∑ p ∈ x.support, TRA.ei X 1 c' p.2 * a p := by
        simp only [Matrix.mul_apply, sum_mul, mul_sum, mul_assoc]
        exact sum_comm
    _ = 0 := by simp [hXa]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
