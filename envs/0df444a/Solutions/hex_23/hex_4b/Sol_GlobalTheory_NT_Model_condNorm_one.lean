-- Prove2me | solution 1 for GlobalTheory.NT.Model.condNorm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:28:34.851413+00:00
-- url     : https://prove2.me/submissions/1c82768d-2284-46dc-8b9d-766e5cf0727d

import Mathlib
import Definitions.hex_3c.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_SmulCommClassGalIntegers
import Definitions.hex_4b.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PowEqPowIffModEqOfIsPrimitiveRoot
import Theorems.hex_a6.hex_12.Thm_GlobalTheory_NT_Model_heckeVal_one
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


section
noncomputable section
namespace GlobalTheory.NT.Model
open NumberField IsDedekindDomain GlobalTheory.NT
private theorem algEquiv_self_eq_one {K : Type} [Field K] (σ : K ≃ₐ[K] K) : σ = 1 :=
  AlgEquiv.ext fun x => by simpa using σ.commutes x
private theorem heckeVal_self_eq_one {K : Type} [Field K] [NumberField K] (χ : (K ≃ₐ[K] K) →* ℂˣ)
    (p : HeightOneSpectrum (𝓞 K)) : heckeVal K χ p = 1 := by
  have hχ : χ = 1 := MonoidHom.ext fun σ => by rw [algEquiv_self_eq_one σ, map_one, MonoidHom.one_apply]
  subst hχ
  exact heckeVal_one p
private theorem heckeIdeal_self_eq_one {K : Type} [Field K] [NumberField K] (χ : (K ≃ₐ[K] K) →* ℂˣ)
    (I : Ideal (𝓞 K)) : heckeIdeal K χ I = 1 := by
  unfold heckeIdeal
  simp [heckeVal_self_eq_one]
example : NormOne 7 1 2 := ⟨-1, 1, by norm_num⟩
example : NormOne 7 2 7 := ⟨-1, 1, by norm_num⟩
section Cyc
open IsCyclotomicExtension.Rat
variable {K : Type} (L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable (m : ℕ) [NeZero m] (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {m} ℚ F]
end Cyc
section Cyc2
open IsCyclotomicExtension.Rat
variable (m : ℕ) [NeZero m] (F : Type) [Field F] [NumberField F] [IsCyclotomicExtension {m} ℚ F]
end Cyc2
example : bigQ ℚ (CyclotomicField 4 ℚ) = 4 :=
  @bigQ_four _ _ _ (CyclotomicField.isCyclotomicExtension 4 ℚ)
end GlobalTheory.NT.Model
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.NT GlobalTheory.NT.Model
open NumberField IsDedekindDomain GlobalTheory.NT
namespace GlobalTheory.NT.Model
theorem _root_.solution {K : Type} [Field K] [NumberField K] (χ : (K ≃ₐ[K] K) →* ℂˣ) : condNorm K χ = 1 := by
  have hmod : IsModulus K χ ⊤ := by
    unfold IsModulus
    refine ⟨top_ne_bot, fun 𝔭 _ => ?_, fun α β _ => ?_⟩
    · rw [heckeVal_self_eq_one]
      exact one_ne_zero
    · rw [heckeIdeal_self_eq_one, heckeIdeal_self_eq_one]
  unfold condNorm
  apply le_antisymm
  · exact Nat.sInf_le ⟨⊤, hmod, Ideal.absNorm_top⟩
  · refine le_csInf ⟨1, ⊤, hmod, Ideal.absNorm_top⟩ ?_
    rintro n ⟨𝔪, h𝔪, rfl⟩
    unfold IsModulus at h𝔪
    exact Nat.one_le_iff_ne_zero.mpr fun h0 => h𝔪.1 (Ideal.absNorm_eq_zero_iff.mp h0)
end GlobalTheory.NT.Model
