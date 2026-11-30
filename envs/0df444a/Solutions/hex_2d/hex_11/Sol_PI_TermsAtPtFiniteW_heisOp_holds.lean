-- Prove2me | solution 1 for PI.TermsAtPtFiniteW.heisOp_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:59:25.421819+00:00
-- url     : https://prove2.me/submissions/6824c720-0502-4145-a0e4-8d8ea7b6cf5d

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Definitions.hex_bd.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_HeisOpHolds
import Theorems.hex_af.hex_b4.Thm_PI_TermsAtPtFiniteW_HeisW_nilF_apply
import Theorems.hex_e6.hex_5c.Thm_PI_TermsAtPtFiniteW_HeisW_heis_eq
import Theorems.hex_eb.hex_34.Thm_PI_TermsAtPtFiniteW_HeisW_nil_e
import Theorems.hex_fd.hex_1f.Thm_PI_TermsAtPtFiniteW_HeisW_nil3
import Theorems.hex_32.hex_26.Thm_PI_TermsAtPtFiniteW_HeisW_isom_nil
import Theorems.hex_a6.hex_7a.Thm_PI_TermsAtPtFiniteW_HeisW_nil_mem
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
open PI PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef HeisW
namespace PI.TermsAtPtFiniteW
theorem _root_.solution : HeisOp := by
  intro E _ _ _ S r T Λ F a s hint he ha hea hsO hs
  have hiso : ∀ c d, S.hT (F.fl.e c) (F.fl.e d) = 0 := F.fl.e_iso
  have h3 := nil3 F.fl.e a s hiso hea
  have hfg : (LinearMap.id + nilF F.fl.e a s) ∘ₗ
      (LinearMap.id - nilF F.fl.e a s + nilF F.fl.e a s ∘ₗ nilF F.fl.e a s) = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, map_sub, h3]
    abel
  have hgf : (LinearMap.id - nilF F.fl.e a s + nilF F.fl.e a s ∘ₗ nilF F.fl.e a s) ∘ₗ
      (LinearMap.id + nilF F.fl.e a s) = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
      map_add, map_sub, h3]
    abel
  refine ⟨LinearEquiv.ofLinear _ _ hfg hgf, ?_, fun v => ?_⟩
  swap
  · simp [LinearEquiv.ofLinear_apply, heis_eq]
  simp only [NLam, Set.mem_setOf_eq, IsAutLam]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y
    simp only [LinearEquiv.ofLinear_apply, LinearMap.add_apply, LinearMap.id_apply]
    exact isom_nil F.fl.e a s hiso hea hs x y
  · unfold Formalism.HermitianLatticesTheory.gmap
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      intro v hv
      simp only [Submodule.mem_comap, LinearMap.coe_restrictScalars, LinearEquiv.coe_coe,
        LinearEquiv.ofLinear_apply, LinearMap.add_apply, LinearMap.id_apply]
      exact Λ.add_mem hv (nil_mem Λ F.fl.e a s hint he ha hsO hv)
    · intro v hv
      rw [Submodule.mem_map]
      refine ⟨v - nilF F.fl.e a s v + nilF F.fl.e a s (nilF F.fl.e a s v), ?_, ?_⟩
      · have h1 := nil_mem Λ F.fl.e a s hint he ha hsO hv
        exact Λ.add_mem (Λ.sub_mem hv h1) (nil_mem Λ F.fl.e a s hint he ha hsO h1)
      · simp only [LinearMap.coe_restrictScalars, LinearEquiv.coe_coe, LinearEquiv.ofLinear_apply,
          LinearMap.add_apply, LinearMap.id_apply, map_add, map_sub, h3]
        abel
  · intro j x hx
    have hN : nilF F.fl.e a s x = 0 := by
      have hle : F.fl.Xa (j + 1) ≤ LinearMap.ker (nilF F.fl.e a s) := by
        show Submodule.span E (F.fl.e '' {i | i.1 < j + 1}) ≤ _
        rw [Submodule.span_le]
        rintro _ ⟨i, -, rfl⟩
        exact LinearMap.mem_ker.2 (nil_e F.fl.e a s hiso hea i)
      exact LinearMap.mem_ker.1 (hle hx)
    simp [LinearEquiv.ofLinear_apply, hN]
  · intro x hx
    have hx' : ∀ c, S.hT (F.fl.e c) x = 0 := by
      intro c
      have hmem : F.fl.e c ∈ Xsp F := by
        show F.fl.e c ∈ Submodule.span E (Set.range F.fl.e)
        exact Submodule.subset_span ⟨c, rfl⟩
      simp only [orth, Submodule.mem_iInf, LinearMap.mem_ker] at hx
      exact hx _ hmem
    simp only [LinearEquiv.ofLinear_apply, LinearMap.add_apply, LinearMap.id_apply, add_sub_cancel_left]
    rw [nilF_apply]
    refine Submodule.sum_mem _ fun c _ => ?_
    rw [hx' c, zero_smul, zero_add]
    refine Submodule.smul_mem _ _ ?_
    show F.fl.e c ∈ Submodule.span E (Set.range F.fl.e)
    exact Submodule.subset_span ⟨c, rfl⟩
end PI.TermsAtPtFiniteW
