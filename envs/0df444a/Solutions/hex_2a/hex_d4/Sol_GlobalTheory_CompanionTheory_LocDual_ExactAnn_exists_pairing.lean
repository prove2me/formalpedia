-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.ExactAnn.exists_pairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:41:56.390872+00:00
-- url     : https://prove2.me/submissions/1b2bb5b1-ab7d-49a5-86c1-88c4b014619c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_a9.hex_58.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_MemOfMkMemRange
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.ExactAnn
variable {k : Type*} [Field k] {E E' F : Type*} [AddCommGroup E] [Module k E] [AddCommGroup E']
  [Module k E'] [AddCommGroup F] [Module k F]
namespace GlobalTheory.CompanionTheory.LocDual.ExactAnn
theorem _root_.solution (Z : Submodule k E) (Z' : Submodule k E') (M C : Submodule k F)
    (cup : E →ₗ[k] E' →ₗ[k] F) (hM : ∀ a ∈ Z, ∀ b ∈ Z', cup a b ∈ M) (z0 : F)
    (hz0C : z0 ∉ C) (hline : ∀ z ∈ M, ∃ a : k, z - a • z0 ∈ C) :
    ∃ Φ : ↥Z →ₗ[k] ↥Z' →ₗ[k] k, ∀ (a : ↥Z) (b : ↥Z'), Φ a b = 0 ↔ cup a b ∈ C := by
  classical
  have huniq : ∀ z : F, ∀ a a' : k, z - a • z0 ∈ C → z - a' • z0 ∈ C → a = a' := by
    intro z a a' h h'
    by_contra hne
    have hd : (a' - a) • z0 ∈ C := by
      have := C.sub_mem h h'
      rwa [show z - a • z0 - (z - a' • z0) = (a' - a) • z0 by rw [sub_smul]; abel] at this
    have hne' : a' - a ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    apply hz0C
    have := C.smul_mem (a' - a)⁻¹ hd
    rwa [smul_smul, inv_mul_cancel₀ hne', one_smul] at this
  let g : ↥M → k := fun z => (hline z z.2).choose
  have hg : ∀ z : ↥M, (z : F) - g z • z0 ∈ C := fun z => (hline z z.2).choose_spec
  let f : ↥M →ₗ[k] k :=
    { toFun := g
      map_add' := fun z w => huniq _ _ _ (hg (z + w)) (by
        convert C.add_mem (hg z) (hg w) using 1
        rw [Submodule.coe_add, add_smul]
        abel)
      map_smul' := fun c z => by
        simp only [RingHom.id_apply, smul_eq_mul]
        refine huniq _ _ _ (hg (c • z)) ?_
        convert C.smul_mem c (hg z) using 1
        rw [Submodule.coe_smul, smul_sub, mul_smul] }
  refine ⟨LinearMap.mk₂ k (fun a b => f ⟨cup a b, hM a a.2 b b.2⟩) ?_ ?_ ?_ ?_, ?_⟩
  · intro a a' b
    rw [← map_add]
    congr 1
    ext
    simp
  · intro c a b
    rw [← map_smul]
    congr 1
    ext
    simp
  · intro a b b'
    rw [← map_add]
    congr 1
    ext
    simp
  · intro c a b
    rw [← map_smul]
    congr 1
    ext
    simp
  · intro a b
    rw [LinearMap.mk₂_apply]
    change g ⟨cup a b, hM a a.2 b b.2⟩ = 0 ↔ _
    constructor
    · intro h0
      have := hg ⟨cup a b, hM a a.2 b b.2⟩
      rwa [h0, zero_smul, sub_zero] at this
    · intro hC
      exact huniq _ _ _ (hg ⟨cup a b, hM a a.2 b b.2⟩) (by rwa [zero_smul, sub_zero])
end GlobalTheory.CompanionTheory.LocDual.ExactAnn
