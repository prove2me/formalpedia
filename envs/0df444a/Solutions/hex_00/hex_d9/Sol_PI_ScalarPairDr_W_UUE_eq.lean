-- Prove2me | solution 1 for PI.ScalarPairDr.W.UUE_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:43:45.076884+00:00
-- url     : https://prove2.me/submissions/a8a8b9ea-6cb5-4d59-9fa5-854b70b85876

import Mathlib
import Definitions.hex_c1.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_XLeOrthXplus
import Definitions.hex_ef.hex_b9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarPairOrthogonal_MemThPairs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open scoped Classical
open PI PI.ScalarPairDr PI.ScalarPairDr.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} (Λ : Submodule (𝓞 E) S.V) {r : ℕ} {T T' : E}
namespace PI.ScalarPairDr.W
theorem _root_.solution (F : LFlag S r T) (F' : LFlag S r T') (hz : F.zt = F.fl.z) (hz' : F'.zt = F'.fl.z)
    (hX : Xsp F ≤ spanE S (XLam Λ F)) (hX' : Xsp F' ≤ spanE S (XLam Λ F')) :
    UUE Λ F F' = Submodule.span E (Set.range (Sum.elim F.fl.fvec F'.fl.fvec)) := by
  have hfv : ∀ i, F.fl.fvec i ∈ Submodule.span E (Set.range (Sum.elim F.fl.fvec F'.fl.fvec)) :=
    fun i => Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hfv' : ∀ i, F'.fl.fvec i ∈ Submodule.span E (Set.range (Sum.elim F.fl.fvec F'.fl.fvec)) :=
    fun i => Submodule.subset_span ⟨Sum.inr i, rfl⟩
  have hXF : Xsp F ≤ Submodule.span E (Set.range (Sum.elim F.fl.fvec F'.fl.fvec)) := by
    unfold Xsp Formalism.MainNotions.S.FlagG.X
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have he : F.fl.fvec (Fin.castSucc a) = F.fl.e a := by simp [Formalism.MainNotions.S.FlagG.fvec]
    rw [← he]
    exact hfv _
  have hXF' : Xsp F' ≤ Submodule.span E (Set.range (Sum.elim F.fl.fvec F'.fl.fvec)) := by
    unfold Xsp Formalism.MainNotions.S.FlagG.X
    rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    have he : F'.fl.fvec (Fin.castSucc a) = F'.fl.e a := by simp [Formalism.MainNotions.S.FlagG.fvec]
    rw [← he]
    exact hfv' _
  have hzF : F.zt ∈ Submodule.span E (Set.range (Sum.elim F.fl.fvec F'.fl.fvec)) := by
    have he : F.fl.fvec (Fin.last r) = F.fl.z := by simp [Formalism.MainNotions.S.FlagG.fvec]
    rw [hz, ← he]
    exact hfv _
  have hzF' : F'.zt ∈ Submodule.span E (Set.range (Sum.elim F.fl.fvec F'.fl.fvec)) := by
    have he : F'.fl.fvec (Fin.last r) = F'.fl.z := by simp [Formalism.MainNotions.S.FlagG.fvec]
    rw [hz', ← he]
    exact hfv' _
  apply le_antisymm
  · unfold UUE spanE
    rw [Submodule.span_le]
    intro u hu
    change u ∈ UU Λ F F' at hu
    unfold UU at hu
    obtain ⟨y1, hy1, d, hd, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨y2, hy2, c, hc, rfl⟩ := Submodule.mem_sup.mp hy1
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy2
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hb
    obtain ⟨t', rfl⟩ := Submodule.mem_span_singleton.mp hd
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact hXF (show a ∈ Λ ∧ a ∈ Xsp F from ha).2
    · exact Submodule.smul_of_tower_mem _ t hzF
    · exact hXF' (show c ∈ Λ ∧ c ∈ Xsp F' from hc).2
    · exact Submodule.smul_of_tower_mem _ t' hzF'
  · rw [Submodule.span_le]
    have hXU : ∀ v, v ∈ XLam Λ F → v ∈ UU Λ F F' := fun v hv => by
      unfold UU
      exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left hv))
    have hXU' : ∀ v, v ∈ XLam Λ F' → v ∈ UU Λ F F' := fun v hv => by
      unfold UU
      exact Submodule.mem_sup_left (Submodule.mem_sup_right hv)
    have hS : spanE S (XLam Λ F) ≤ UUE Λ F F' := by
      unfold UUE spanE
      exact Submodule.span_mono (fun v hv => hXU v hv)
    have hS' : spanE S (XLam Λ F') ≤ UUE Λ F F' := by
      unfold UUE spanE
      exact Submodule.span_mono (fun v hv => hXU' v hv)
    have hzU : F.zt ∈ UUE Λ F F' := by
      unfold UUE spanE
      apply Submodule.subset_span
      change F.zt ∈ UU Λ F F'
      unfold UU
      exact Submodule.mem_sup_left (Submodule.mem_sup_left
        (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)))
    have hzU' : F'.zt ∈ UUE Λ F F' := by
      unfold UUE spanE
      apply Submodule.subset_span
      change F'.zt ∈ UU Λ F F'
      unfold UU
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    rintro _ ⟨i, rfl⟩
    rcases i with i | i
    · refine Fin.lastCases ?_ (fun a => ?_) i
      · simp only [Sum.elim_inl, Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_last]
        rw [← hz]
        exact hzU
      · simp only [Sum.elim_inl, Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_castSucc]
        exact hS (hX (show F.fl.e a ∈ Xsp F by
          unfold Xsp Formalism.MainNotions.S.FlagG.X
          exact Submodule.subset_span ⟨a, rfl⟩))
    · refine Fin.lastCases ?_ (fun a => ?_) i
      · simp only [Sum.elim_inr, Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_last]
        rw [← hz']
        exact hzU'
      · simp only [Sum.elim_inr, Formalism.MainNotions.S.FlagG.fvec, Fin.snoc_castSucc]
        exact hS' (hX' (show F'.fl.e a ∈ Xsp F' by
          unfold Xsp Formalism.MainNotions.S.FlagG.X
          exact Submodule.subset_span ⟨a, rfl⟩))
end PI.ScalarPairDr.W
