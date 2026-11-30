-- Prove2me | solution 1 for PI.OmLocU.fibHens_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:37:34.307328+00:00
-- url     : https://prove2.me/submissions/2fb9bc1e-fde7-4a61-b839-268cd717ef92

import Mathlib
import Definitions.hex_61.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_IsCompactSpanRange
import Definitions.hex_70.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalUnitaryOrbits_CrossMSmulRight
import Theorems.hex_78.hex_14.Thm_PI_OmLocU_hR_mem_oEv
import Theorems.hex_24.hex_d4.Thm_PI_OmLocU_crossM_add_left
import Theorems.hex_1a.hex_da.Thm_PI_OmLocU_mem_hN
import Theorems.hex_26.hex_c2.Thm_PI_OmLocU_rem_mem
import Theorems.hex_66.hex_90.Thm_PI_OmLocU_crossM_smul_right
import Theorems.hex_dc.hex_4f.Thm_PI_OmLocU_coe_dH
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
open PI PI.OmLocU
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain MeasureTheory Topology
  Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
  (Λ : Set (Fin n → E))
variable (ψ : AddChar (AF F) ℂ)
namespace PI.OmLocU
theorem _root_.solution (a : ℕ) (Y : TupV (E := E) v n a) (h : HensOnto σ J v Λ ψ a Y) :
    FibHens σ J ψ v Λ a Y := by
  intro hG ϖ hϖ hσ hJ y hy hyY
  have hSD : IsSDLoc σ J v Λ := hG.2.2.1
  have h0 : ϖ ≠ 0 := by
    intro hz
    unfold IsUnif at hϖ
    rw [hz, Valuation.map_zero] at hϖ
    exact WithZero.coe_ne_zero hϖ.symm
  have hint : ϖ ∈ v.adicCompletionIntegers F := by
    rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
    unfold IsUnif at hϖ
    rw [hϖ]
    first
    | (exact WithZero.coe_le_one.2 (by decide))
    | decide
    | simp
    | (norm_num [← WithZero.coe_one])
  have hPO : ∀ i j, gramR (Fv F v) σ J y i j - gramR (Fv F v) σ J Y i j ∈ PO (E := E) v ϖ := by
    intro i j
    obtain ⟨c, hc, e⟩ := (mem_hN σ v ϖ h0 a 0 _).1 hyY i j
    refine ⟨c, hc, ?_⟩
    rw [zero_add, pow_one] at e
    exact e
  refine ⟨dH σ J v hσ hJ y, fun k => ?_, fun k Z hZ W hW => ?_⟩
  · ext S
    constructor
    · rintro ⟨W, hW, rfl⟩
      unfold lamN PI.VolStabSW.smulSub at hW
      obtain ⟨W', hW', rfl⟩ := AddSubgroup.mem_map.1 hW
      rw [mem_hN σ v ϖ h0]
      intro i j
      refine ⟨crossM σ J y W' i j, oEv_add v (hR_mem_oEv σ J v Λ hSD (hy i) (hW' j))
        (hR_mem_oEv σ J v Λ hSD (hW' i) (hy j)), ?_⟩
      rw [coe_dH]
      exact crossM_smul_right σ J v _ y W' i j
    · intro hS
      unfold hN PI.VolStabSW.smulSub at hS
      obtain ⟨S', hS', rfl⟩ := AddSubgroup.mem_map.1 hS
      obtain ⟨W0, hW0, hW0e⟩ := h hG ϖ hϖ y hy hPO S' hS'
      refine AddSubgroup.mem_map.2 ⟨(ϖ ^ (k + 1)) • W0, ?_, ?_⟩
      · unfold lamN PI.VolStabSW.smulSub
        exact AddSubgroup.mem_map.2 ⟨W0, hW0, rfl⟩
      · apply Subtype.ext
        ext i j
        rw [coe_dH]
        show crossM σ J y ((ϖ ^ (k + 1)) • W0) i j =
          ((ϖ ^ (k + 1)) • (S' : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E))) i j
        rw [crossM_smul_right, hW0e, Matrix.smul_apply, Algebra.smul_def]
        rfl
  · refine rem_mem σ J v Λ hSD ϖ h0 hint hZ hW _ ?_
    show gramR (Fv F v) σ J (y + Z + W) - gramR (Fv F v) σ J (y + Z) -
      ((dH σ J v hσ hJ y W : HermR (Fv F v) σ a) : Matrix (Fin a) (Fin a) (Fv F v ⊗[F] E)) = _
    rw [coe_dH, gramR_add σ J (y + Z) W, crossM_add_left]
    abel
end PI.OmLocU
