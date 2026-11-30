-- Prove2me | solution 1 for GlobalTheory.CongTop.exists_topology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:21:10.475127+00:00
-- url     : https://prove2.me/submissions/3d1dc703-e52a-46ba-83f4-c424f5e93f12

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_d5.hex_a1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AdelstabL
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Theorems.hex_db.hex_87.Thm_GlobalTheory_CongTop_exists_nat_mem_nhds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_30.Thm_Formalism_UG_P_levelaf_decomp
import Theorems.hex_d7.hex_7e.Thm_Formalism_UG_P_levelaf_denom
import Theorems.hex_3e.hex_4e.Thm_Formalism_UG_P_levelaf_tmul_mem
import Theorems.hex_71.hex_06.Thm_GlobalTheory_AdeleCocompact_isCompact_integral
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MeasureTheory Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
open Matrix Topology Filter IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CongTop
open Formalism.UG Formalism.UG.P
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.CongTop
theorem _root_.solution (σ : E →ₐ[F] E) : ∃ t : TopologicalSpace (E ⊗[F] Af F),
    IsTopologicalRing (E ⊗[F] Af F) ∧ T2Space (E ⊗[F] Af F) ∧ SecondCountableTopology (E ⊗[F] Af F) ∧
    IsOpen (IntAf F E : Set (E ⊗[F] Af F)) ∧ IsCompact (IntAf F E : Set (E ⊗[F] Af F)) ∧
    Continuous (sigR σ (Af F)) ∧
    ∀ W ∈ 𝓝 (0 : E ⊗[F] Af F), ∃ g : ℕ, 1 ≤ g ∧ (g : E ⊗[F] Af F) ∈ W := by
  haveI : Module.Finite F E := Module.Finite.of_restrictScalars_finite ℚ F E
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField F
  haveI := GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele F
  letI : Algebra (Af F) (E ⊗[F] Af F) := Algebra.TensorProduct.rightAlgebra
  let e : (Fin (Module.finrank F E) → Af F) ≃ₗ[Af F] E ⊗[F] Af F :=
    (Algebra.TensorProduct.basis (Af F) (Module.finBasis F E)).equivFun.symm.trans
      (Algebra.TensorProduct.commRight F (Af F) E).toLinearEquiv
  haveI : Module.Finite (Af F) (E ⊗[F] Af F) := Module.Finite.equiv e
  letI t : TopologicalSpace (E ⊗[F] Af F) := moduleTopology (Af F) (E ⊗[F] Af F)
  haveI : IsModuleTopology (Af F) (E ⊗[F] Af F) := ⟨rfl⟩
  haveI : IsTopologicalRing (E ⊗[F] Af F) := IsModuleTopology.isTopologicalRing (Af F) _
  let h : (E ⊗[F] Af F) ≃ₜ (Fin (Module.finrank F E) → Af F) :=
    { e.symm.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap }
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := ℤ) (M := 𝓞 E)
  let φ : (Fin m → Af F) →ₗ[Af F] E ⊗[F] Af F :=
    Fintype.linearCombination (Af F) fun j => algebraMap (𝓞 E) E (b j) ⊗ₜ[F] (1 : Af F)
  have hsm : ∀ (r : Af F) (x : E ⊗[F] Af F), r • x = ((1 : E) ⊗ₜ[F] r) * x := fun r x => rfl
  have hφ : ∀ r, φ r = ∑ j, algebraMap (𝓞 E) E (b j) ⊗ₜ[F] r j := fun r => by
    simp [φ, Fintype.linearCombination_apply, hsm]
  have him : (IntAf F E : Set (E ⊗[F] Af F)) = φ '' Set.pi Set.univ fun _ => (intAd F : Set (Af F)) := by
    ext s
    constructor
    · intro hs
      obtain ⟨r, hr, e⟩ := levelaf_decomp b hb hs
      exact ⟨r, fun j _ => hr j, (hφ r).trans e.symm⟩
    · rintro ⟨r, hr, rfl⟩
      rw [hφ]
      exact sum_mem fun j _ => levelaf_tmul_mem _ (hr j trivial)
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨d, hd, hx⟩ := levelaf_denom x
    have hx' : levelafC E d * x ∈ (IntAf F E : Set (E ⊗[F] Af F)) := hx
    rw [him] at hx'
    obtain ⟨r, -, hr⟩ := hx'
    refine ⟨algebraMap F (Af F) (algebraMap (𝓞 F) F d)⁻¹ • r, ?_⟩
    have hd' : algebraMap (𝓞 F) F d ≠ 0 := by simpa using hd
    rw [map_smul, hr, hsm, levelafC, ← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
      IsScalarTower.algebraMap_apply (𝓞 F) F (Af F), ← map_mul, inv_mul_cancel₀ hd', map_one, one_mul,
      ← Algebra.TensorProduct.one_def, one_mul]
  have hio : IsOpen (intAd F : Set (Af F)) :=
    RestrictedProduct.isOpen_forall_mem (R := fun v : HeightOneSpectrum (𝓞 F) => v.adicCompletion F)
      (A := fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F)))
      fun _ => Valued.isOpen_valuationSubring _
  refine ⟨t, inferInstance, h.isEmbedding.t2Space, h.secondCountableTopology, ?_, ?_, ?_, fun W hW => ?_⟩
  · rw [him]
    exact IsModuleTopology.isOpenMap_of_surjective hsurj _ (isOpen_set_pi Set.finite_univ fun _ _ => hio)
  · rw [him]
    exact (isCompact_univ_pi fun _ => GlobalTheory.AdeleCocompact.isCompact_integral F).image
      (IsModuleTopology.continuous_of_linearMap φ)
  · let s : E ⊗[F] Af F →ₗ[Af F] E ⊗[F] Af F :=
      { toFun := sigR σ (Af F)
        map_add' := map_add _
        map_smul' := fun r x => by
          rw [RingHom.id_apply, hsm, hsm, map_mul]
          congr 1
          simp [sigR] }
    exact IsModuleTopology.continuous_of_linearMap s
  · have hc : Continuous (algebraMap (Af F) (E ⊗[F] Af F)) :=
      IsModuleTopology.continuous_of_linearMap (Algebra.linearMap (Af F) (E ⊗[F] Af F))
    obtain ⟨g, hg, hgW⟩ := exists_nat_mem_nhds F _ (hc.continuousAt.preimage_mem_nhds (by rwa [map_zero]))
    exact ⟨g, hg, by simpa using hgW⟩
end GlobalTheory.CongTop
