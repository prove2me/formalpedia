-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.wd_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:50:50.42949+00:00
-- url     : https://prove2.me/submissions/25ee4c76-d8df-490a-baf9-57cba6fbb858

import Definitions.hex_29.hex_6f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_WeightedA
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_93.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_TensorProductsG2_WeightedB
import Theorems.hex_70.hex_54.Thm_ReciprocityTheory_ChartRestriction_DS_G2_wdF_add
import Theorems.hex_85.hex_68.Thm_ReciprocityTheory_ChartRestriction_DS_G2_wdF_smul
import Theorems.hex_8e.hex_98.Thm_ReciprocityTheory_ChartRestriction_DS_G2_wdF_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6e.hex_49.Thm_PI_UnitaryGroupMassFormula_PolyCoef_IsPD_add
import Theorems.hex_1b.hex_02.Thm_PI_UnitaryGroupMassFormula_PolyCoef_Sep_add
import Theorems.hex_4a.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_AdmA_add
import Theorems.hex_0b.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_AdmA_zero
import Theorems.hex_2c.hex_79.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_add
import Theorems.hex_4e.hex_de.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_casimir
import Theorems.hex_9a.hex_a5.Thm_ReciprocityTheory_ChartRestriction_DS_datumV_isKIrrHW
import Theorems.hex_a7.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_icx_eabV_congr
import Theorems.hex_b8.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_icx_eab_eq
import Theorems.hex_21.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_mir_inUJ_iff
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_ac.hex_2a.Thm_ReciprocityTheory_ChartRestriction_DS_r0bG
import Theorems.hex_04.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_wdCoef_cont
import Theorems.hex_f7.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_wdCoef_eab
import Theorems.hex_b3.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_wdCoef_eword
import Theorems.hex_45.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_wdCoef_smooth
import Theorems.hex_ea.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_wdWord_append
import Theorems.hex_35.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_wd_memLp_iff
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
variable {n : ℕ} {ε : Fin n → Bool}
variable {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)} {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)}
  {v₀ : T.V}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) (i : Fin n) (w : L2 ε)
    (hw : ∀ x ∈ datumV ε Ψ v₀, MemLp (wdF ε (wdCoef ε w x)) 2 (Formalism.REAL.muG ε)) :
    ∀ v ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ v₀), MemLp (wdF ε (wdCoef ε w v)) 2 (Formalism.REAL.muG ε) := by
  have hK := datumV_isKIrrHW hP hv₀
  have : FiniteDimensional ℂ (datumV ε Ψ v₀) := hK.1
  set W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ) := (datumV ε Ψ v₀).map (wdCoef ε w) with hWdef
  have hWf : FiniteDimensional ℂ W := inferInstance
  have key := r0bG n ε W ((casVal lam : ℝ) : ℂ) (1 / 2) hWf (by norm_num)
    (by rintro f ⟨x, -, rfl⟩; exact wdCoef_smooth w x)
    (by
      rintro f ⟨x, hx, rfl⟩ a b hab
      exact ⟨wdCoef ε w (smE ε (rreg ε) a b x), ⟨_, hK.2.1 a b hab x hx, rfl⟩,
        fun g hg => wdCoef_eab w x a b ((mir_inUJ_iff ε g).1 hg)⟩)
    (by
      rintro f ⟨x, hx, rfl⟩ g hg
      have hg' := (mir_inUJ_iff ε g).1 hg
      have e1 : ∀ a b, Formalism.REAL.Eab ε a b (Formalism.REAL.Eab ε b a (wdCoef ε w x)) g =
          wdCoef ε w (smE ε (rreg ε) a b (smE ε (rreg ε) b a x)) g := by
        intro a b
        rw [icx_eab_eq, icx_eabV_congr (fun g' hg'' => wdCoef_eab w x b a hg'') a b hg', ← icx_eab_eq]
        exact wdCoef_eab w _ a b hg'
      have e2 : wdCoef ε w (casimir (smE ε (rreg ε)) x) g =
          ∑ a, ∑ b, wdCoef ε w (smE ε (rreg ε) a b (smE ε (rreg ε) b a x)) g := by
        unfold casimir
        simp only [LinearMap.sum_apply, Module.End.mul_apply, map_sum, Finset.sum_apply]
      show ∑ a, ∑ b, Formalism.REAL.Eab ε a b (Formalism.REAL.Eab ε b a (wdCoef ε w x)) g = _
      simp only [e1]
      rw [← e2, datumV_casimir hP v₀ x hx, map_smul, Pi.smul_apply, smul_eq_mul])
    (by rintro f ⟨x, hx, rfl⟩; exact (wd_memLp_iff i (wdCoef_cont w (x : L2 ε))).1 (hw x hx))
  let Q : Submodule ℂ (smD ε (rreg ε)) :=
    { carrier := {x | ∀ l, MemLp (wdF ε (wdCoef ε w (wdWord ε l x))) 2 (Formalism.REAL.muG ε)}
      add_mem' := by
        intro x y hx hy l
        simp only [Set.mem_ofPred_eq, map_add, wdF_add] at *
        exact (hx l).add (hy l)
      zero_mem' := by
        intro l
        simp only [map_zero, wdF_zero]
        exact MemLp.zero
      smul_mem' := by
        intro c x hx l
        simp only [Set.mem_ofPred_eq, map_smul, wdF_smul] at *
        exact (hx l).const_smul c }
  have hdat : datumV ε Ψ v₀ ≤ Q := by
    intro x hx l
    obtain ⟨hs, hi, -⟩ := key l [] (wdCoef ε w x) (wdCoef ε w x) ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩
    have h1 := (wd_memLp_iff i (Formalism.REAL.continuous_smooth_on_group_eval hs)).2 hi
    have e : wdF ε (Formalism.REAL.Eword ε l (wdCoef ε w x)) = wdF ε (wdCoef ε w (wdWord ε l x)) := by
      funext g
      simp only [wdF]
      rw [wdCoef_eword w x l _ g.2]
    rw [e] at h1
    exact h1
  have hstab : ∀ a b, ∀ v ∈ Q, smE ε (rreg ε) a b v ∈ Q := by
    intro a b v hv l
    show MemLp _ 2 _
    rw [wdWord_append]
    exact hv _
  have hle : genSub (smE ε (rreg ε)) (datumV ε Ψ v₀) ≤ Q := sInf_le ⟨hdat, hstab⟩
  intro v hv
  exact hle hv []
end ReciprocityTheory.ChartRestriction.DS.G2
