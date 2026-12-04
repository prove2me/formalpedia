-- Prove2me | solution 1 for GlobalTheory.ConjGal.jumps_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:49:25.470481+00:00
-- url     : https://prove2.me/submissions/cc14b806-9060-49bd-85f8-9ad19909ceac

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_04.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicHodgePropertiesConjInvariant
import Definitions.hex_20.hex_21.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharpolyWeilDelignePotSemistableEnlargeCoefficie
import Definitions.hex_d0.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPotentiallySemistableCoefficientFieldEnlarge
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeilDeligneParamAboveLIndependentLocalEmbedding
import Definitions.hex_39.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsContinuousLadicGalRepModelFiniteExtHost
import Definitions.hex_f9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFinitePlaceOverLOfHostEmbeddingQbar
import Definitions.hex_9a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompletionEmbeddingInducingHostEmbedding
import Definitions.hex_de.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DeRhamGaloisSideIffDeRhamAtLocalEmbedding
import Definitions.hex_88.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WdConjAbove
import Theorems.hex_79.hex_45.Thm_GlobalTheory_ConjGal_cont_conj
import Theorems.hex_1c.hex_6c.Thm_GlobalTheory_ConjGal_dR_conj
import Theorems.hex_6c.hex_75.Thm_CrisExtension_Bridge_CrisLoc_CrisExtensionLemmas_main
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e2.hex_b0.Thm_Formalism_L2_Host_ValLL0_toLL
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_74.hex_50.Thm_GlobalTheory_CompactRepField_exists_continuous_model
import Theorems.hex_f5.hex_e1.Thm_GlobalTheory_ConjLocal_local_conj
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_6a.hex_31.Thm_GlobalTheory_DoubleCosetIndicatorSum_main
import Theorems.hex_f8.hex_bb.Thm_GlobalTheory_EmbExt_main
import Theorems.hex_a7.hex_06.Thm_GlobalTheory_IterationConvergence_main
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e6.hex_49.Thm_GlobalTheory_PlaceOfEmb_exists_place_of_emb
import Theorems.hex_6e.hex_fc.Thm_GlobalTheory_PowerTwoNormLowerBound_main
import Theorems.hex_31.hex_b9.Thm_GlobalTheory_Pst_IsJumpsAt_count_eq
import Theorems.hex_8a.hex_d7.Thm_GlobalTheory_RootsOfUnityInjectiveInertiaEigenvalues_main
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_6d.hex_df.Thm_GlobalTheory_SpanQuotientTensor_main
import Theorems.hex_50.hex_8c.Thm_MulPowEq_Bridge_CrisLoc_MulPowEqLemmas_main
import Theorems.hex_67.hex_26.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.ConjGal
open Formalism.BasicNotions.Loc
variable (D : D7) (T : WDTie D.nd D.naut) (W : WDSide D T) (l : ℕ) [Fact l.Prime] (ι : Qbar l ≃+* ℂ)
namespace GlobalTheory.ConjGal
theorem _root_.solution {a : ℕ} (ρ ρ' : G D.host.E D.nd.Om →* GL (Fin a) (Qbar l)) (Pm : GL (Fin a) (Qbar l))
    (hc : ∀ g, ρ' g = Pm⁻¹ * ρ g * Pm)
    (hρ : Continuous (fun g => ((ρ g : GL (Fin a) (Qbar l)) : Matrix (Fin a) (Fin a) (Qbar l))))
    (τ : D.host.E →+* Qbar l)
    (hτ : ∀ w : PlE D.host, (∀ x : 𝓞 D.host.E, ‖τ (x : D.host.E)‖ < 1 ↔ x ∈ w.asIdeal) → W.IsdRW l ι ρ w) :
    W.jumpsW l ι ρ' τ = W.jumpsW l ι ρ τ := by
  have hρ' := cont_conj D l ρ ρ' Pm hc hρ
  obtain ⟨w, hw, hτw⟩ := GlobalTheory.PlaceOfEmb.exists_place_of_emb D l τ
  have d₁ := hτ w hτw
  have d₂ := (dR_conj D T W l ι ρ ρ' Pm hc hρ w hw).2 d₁
  obtain ⟨LL, Bw, hj, -⟩ := W.above l ι ρ w hw
  obtain ⟨L₁, hL₁, ρ₁, c₁, e₁⟩ := GlobalTheory.CompactRepField.exists_continuous_model D l a ρ hρ Bw.LL
  obtain ⟨L₂, hL₂, ρ₂, c₂, e₂⟩ := GlobalTheory.CompactRepField.exists_continuous_model D l a ρ' hρ' Bw.LL
  obtain ⟨τ₁, hτ₁⟩ := GlobalTheory.EmbExt.main D l w _ Bw hj τ hτw L₁ hL₁
  obtain ⟨τ₂, hτ₂⟩ := GlobalTheory.EmbExt.main D l w _ Bw hj τ hτw L₂ hL₂
  obtain ⟨-, H⟩ := W.loc l ι w hw _ Bw hj ((algebraMap ↥Bw.LL.1 (Om l)).comp Bw.toLL) (fun _ => rfl)
  obtain ⟨-, dd₁, -, J₁⟩ := H L₁ hL₁ a ρ₁ c₁
  obtain ⟨-, dd₂, -, J₂⟩ := H L₂ hL₂ a ρ₂ c₂
  rw [e₁] at dd₁ J₁
  rw [e₂] at dd₂ J₂
  have hm₁ : GlobalTheory.Pst.IsModel Bw (GlobalTheory.Pst.resDec D.nd.plOm.1 ρ w) L₁
      (ρ₁.comp (Dec (F := D.host.E) (D.nd.plOm.1 w)).subtype) := ⟨hL₁, by rw [← e₁]; rfl⟩
  have hm₂ : GlobalTheory.Pst.IsModel Bw (GlobalTheory.Pst.resDec D.nd.plOm.1 ρ' w) L₂
      (ρ₂.comp (Dec (F := D.host.E) (D.nd.plOm.1 w)).subtype) := ⟨hL₂, by rw [← e₂]; rfl⟩
  have k₁ := (J₁ τ τ₁ hτ₁).2 (dd₁.1 d₁)
  have k₂ := (J₂ τ τ₂ hτ₂).2 (dd₂.1 d₂)
  have J : GlobalTheory.Pst.IsJumpsAt (D.loc l) Bw (GlobalTheory.Pst.resDec D.nd.plOm.1 ρ w) τ (W.jumpsW l ι ρ τ) :=
    ⟨L₁, _, hm₁, dd₁.1 d₁, τ₁, hτ₁, k₁⟩
  have J' := (GlobalTheory.ConjLocal.local_conj l (D.loc l) D.host.E D.nd.Om _ _ Bw a (GlobalTheory.Pst.resDec D.nd.plOm.1 ρ w)
    (GlobalTheory.Pst.resDec D.nd.plOm.1 ρ' w) Pm⁻¹ (fun g => by
    change ρ' g = Pm⁻¹ * ρ g * Pm⁻¹⁻¹
    rw [hc, inv_inv])).2.2.2 τ _ J
  ext c
  have k₃ := GlobalTheory.Pst.IsJumpsAt.count_eq (D.loc l) hm₂ hτ₂ J' c
  have k₄ := k₂ c
  exact_mod_cast k₄.trans k₃.symm
end GlobalTheory.ConjGal
