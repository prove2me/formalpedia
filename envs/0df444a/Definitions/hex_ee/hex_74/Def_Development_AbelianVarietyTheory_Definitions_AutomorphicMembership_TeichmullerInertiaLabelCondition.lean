-- Prove2me | Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:10:05.004277+00:00
-- url     : https://prove2.me/theorems/ee744f55-42fa-5030-8804-131f7bc55638
-- title:
--   Teichmuller Inertia Label Condition
-- statement:
--   Definitions and structural lemmas for Teichmuller Inertia Label Condition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/TeichmullerInertiaLabelCondition.lean

import Mathlib
import Definitions.hex_84.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MonodromyZeroOfWeilDeligneRepClassIff
import Definitions.hex_41.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TeichmullerRoots
import Definitions.hex_58.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DepthZeroLabelsOfLabelLaws
import Definitions.hex_25.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootsCharpolyPowEqMapPow
import Definitions.hex_65.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTameGenAt
import Definitions.hex_d5.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTeichmullerMaps
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCongOfCongOnFixed
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_94.hex_7f.Thm_Formalism_HC_Frame_TwoGroup_orderOf_eq
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_30.hex_c1.Thm_GlobalTheory_CharpolyPow_roots_charpoly_pow
import Theorems.hex_77.hex_53.Thm_GlobalTheory_Compare_TeichmullerRoots_card_rootsBar
import Theorems.hex_92.hex_53.Thm_GlobalTheory_Compare_TeichmullerRoots_exists_monic_of_stable
import Theorems.hex_c3.hex_75.Thm_GlobalTheory_Compare_TeichmullerRoots_teich_injective
import Theorems.hex_4f.hex_41.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FactorSeriesSupport_IsPowLabel_unique
import Theorems.hex_6a.hex_8b.Thm_GlobalTheory_MemN_exists_teichmuller_maps
import Theorems.hex_78.hex_97.Thm_GlobalTheory_MemTame_exists_tameGenAt
import Theorems.hex_da.hex_e5.Thm_GlobalTheory_TameInertiaGen_exists_tameGenAt
import Theorems.hex_6b.hex_17.Thm_GlobalTheory_TameLabels_card_rootsBar
import Theorems.hex_53.hex_47.Thm_GlobalTheory_TameLabels_rootsBar_mul
import Theorems.hex_84.hex_d6.Thm_GlobalTheory_TameLabels_teich_injective
import Theorems.hex_33.hex_a3.Thm_GlobalTheory_TameLabels_teich_zero
import Theorems.hex_43.hex_8c.Thm_GlobalTheory_TameLabels_wild_of_frob
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_WeilDeligne_IsSmooth_finite_range
import Theorems.hex_aa.hex_fa.Thm_GlobalTheory_WeilDeligne_WDRep_unr_diag
import Theorems.hex_ac.hex_1c.Thm_GlobalTheory_WeilDeligne_WD_card_eig
import Theorems.hex_2f.hex_0d.Thm_GlobalTheory_WeilDeligne_WD_charPol_eq_prod
import Theorems.hex_67.hex_54.Thm_GlobalTheory_WeilDeligne_WD_charPol_monic
import Theorems.hex_e3.hex_23.Thm_GlobalTheory_WeilDeligne_WD_charPol_natDegree
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_27.hex_16.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem
import Theorems.hex_63.hex_13.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_mem_Ine
import Theorems.hex_37.hex_9b.Thm_GlobalTheory_WeilDeligne_WD_inePol_of_not_mem
import Theorems.hex_e8.hex_aa.Thm_GlobalTheory_WeilDeligne_WD_lpChar_mk
import Theorems.hex_39.hex_25.Thm_GlobalTheory_WeilDeligne_WD_lpDim_lpSp
import Theorems.hex_4c.hex_20.Thm_GlobalTheory_WeilDeligne_WD_lpDim_mk
import Theorems.hex_3c.hex_d9.Thm_GlobalTheory_WeilDeligne_WD_lpDual_mk
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_WeilDeligne_WD_lpSum_mk
import Theorems.hex_4e.hex_e9.Thm_GlobalTheory_WeilDeligne_WD_unr_mk
import Theorems.hex_f8.hex_f2.Thm_GlobalTheory_WeilDeligne_Weil_le_Dec
import Theorems.hex_8b.hex_99.Thm_GlobalTheory_WeilDeligne_charpoly_diagEnd
import Theorems.hex_d3.hex_52.Thm_GlobalTheory_WeilDeligne_coe_qPow
import Theorems.hex_35.hex_23.Thm_GlobalTheory_WeilDeligne_deg_ineIncl
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_WeilDeligne_qPow_zero
import Theorems.hex_c7.hex_c3.Thm_GlobalTheory_WeilDeligne_unrChar_apply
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_d6.hex_31.Thm_ReciprocityTheory_Gal_isPlaceOver_placeOf
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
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
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpChar_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_lpSp
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDim_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpDual_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.lpSum_mk
attribute [local simp] GlobalTheory.WeilDeligne.WD.unr_mk
attribute [local simp] GlobalTheory.WeilDeligne.coe_qPow
attribute [local simp] GlobalTheory.WeilDeligne.deg_ineIncl
attribute [local simp] GlobalTheory.WeilDeligne.qPow_zero
attribute [local simp] GlobalTheory.WeilDeligne.unrChar_apply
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
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.CyclotomicNorms Polynomial TensorProduct Module
namespace GlobalTheory.WeilDeligne
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
variable (E) in

def Wild (A : ValuationSubring Ω) : Subgroup (G E Ω) where
  carrier := {σ | ∀ y : Ω, y ≠ 0 → A.valuation (σ y / y - 1) < 1}
  one_mem' := fun y hy => by simp [div_self hy]
  mul_mem' := by
    intro σ τ hσ hτ y hy
    have hz : τ y ≠ 0 := (_root_.map_ne_zero τ).2 hy
    have h1 := hσ _ hz
    have h2 := hτ y hy
    have e : (σ * τ) y / y - 1 =
        (σ (τ y) / τ y - 1) * (τ y / y - 1) + ((σ (τ y) / τ y - 1) + (τ y / y - 1)) := by
      rw [AlgEquiv.mul_apply]; field_simp; ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ (Valuation.map_add_lt _ h1 h2)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) h1
  inv_mem' := by
    intro σ hσ y hy
    have hz : (σ⁻¹ : G E Ω) y ≠ 0 := (_root_.map_ne_zero _).2 hy
    have h1 := hσ _ hz
    have e0 : σ ((σ⁻¹ : G E Ω) y) = y := by
      show (σ * σ⁻¹) y = y
      simp
    rw [e0] at h1
    have h2 : A.valuation (y / (σ⁻¹ : G E Ω) y) = 1 := by
      have := Valuation.map_eq_of_sub_lt A.valuation (x := 1) (y := y / (σ⁻¹ : G E Ω) y)
        (by rwa [map_one])
      rwa [map_one] at this
    have e : (σ⁻¹ : G E Ω) y / y - 1 =
        -((y / (σ⁻¹ : G E Ω) y - 1) / (y / (σ⁻¹ : G E Ω) y)) := by
      field_simp; ring
    rw [e, Valuation.map_neg, map_div₀, h2, div_one]
    exact h1
open Pointwise in

theorem Wild_le_Ine : Wild E A ≤ Ine (F := E) A := by
  intro σ h
  have h1 : ∀ x : Ω, x ≠ 0 → A.valuation (σ x - x) < A.valuation x := fun x hx => by
    have e : σ x - x = (σ x / x - 1) * x := by field_simp
    have h0 : 0 < A.valuation x := zero_lt_iff.mpr (by simpa using hx)
    rw [e, map_mul]
    exact mul_lt_of_lt_one_left h0 (h x hx)
  have h2 : ∀ x : Ω, A.valuation (σ x) = A.valuation x := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact Valuation.map_eq_of_sub_lt _ (h1 x hx)
  refine ⟨?_, fun x hx => ?_⟩
  · change σ • A = A
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← A.valuation_le_one_iff,
      ← A.valuation_le_one_iff, ← h2, AlgEquiv.smul_def, mul_inv_apply]
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · exact (h1 x hx0).trans_le hx
theorem conj_mem_Wild {φ σ : G E Ω} (hφ : φ ∈ Dec (F := E) A) (hσ : σ ∈ Wild E A) :
    φ * σ * φ⁻¹ ∈ Wild E A := by
  intro y hy
  have h := hσ ((φ⁻¹ : G E Ω) y) ((_root_.map_ne_zero _).2 hy)
  rw [← valuation_apply_lt_one_iff hφ, map_sub, map_div₀, mul_inv_apply, map_one] at h
  exact h
variable [IsAlgClosure E Ω]
theorem tame_relation {γ φ : G E Ω} {q : ℕ} (hγ : γ ∈ Ine (F := E) A) (hφ : IsFrob A q φ) :
    (γ ^ q)⁻¹ * (φ * γ * φ⁻¹) ∈ Wild E A := GlobalTheory.TameLabels.wild_of_frob hγ hφ
namespace WDRep
variable {h : IsPlaceOver A w}
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
def tameSpace (a : WDRep h V) : Submodule ℂ V :=
  Representation.invariants (a.ρ.comp ((Wild E A).subgroupOf (Weil h)).subtype)
theorem mem_tameSpace (a : WDRep h V) {v : V} :
    v ∈ a.tameSpace ↔ ∀ σ : Weil h, (σ : G E Ω) ∈ Wild E A → a.ρ σ v = v :=
  ⟨fun hv σ hσ => hv ⟨σ, hσ⟩, fun hv σ => hv σ.1 σ.2⟩
theorem ρ_mem_tameSpace (a : WDRep h V) (σ : Weil h) : ∀ v ∈ a.tameSpace, a.ρ σ v ∈ a.tameSpace := by
  intro v hv
  rw [mem_tameSpace] at hv ⊢
  intro u hu
  have h1 := hv (σ⁻¹ * u * σ⁻¹⁻¹) (conj_mem_Wild (Weil_le_Dec h σ⁻¹.2) hu)
  calc a.ρ u (a.ρ σ v) = a.ρ σ (a.ρ (σ⁻¹ * u * σ⁻¹⁻¹) v) := by
        rw [← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul]; congr 2; group
    _ = a.ρ σ v := by rw [h1]
theorem N_mem_tameSpace (a : WDRep h V) : ∀ v ∈ a.tameSpace, a.N v ∈ a.tameSpace := by
  intro v hv
  rw [mem_tameSpace] at hv ⊢
  intro u hu
  rw [a.comm_apply, deg_eq_zero_iff.mpr (Wild_le_Ine hu), hv u hu, zpow_zero, one_smul]
def tamePart (a : WDRep h V) : WDRep h a.tameSpace where
  ρ := { toFun := fun σ => (a.ρ σ).restrict (a.ρ_mem_tameSpace σ)
         map_one' := by ext; simp
         map_mul' := fun σ τ => by ext; simp }
  N := a.N.restrict a.N_mem_tameSpace
  smooth := a.smooth.of_le fun σ hσ => by ext; simp [hσ]
  semisimple σ := End.IsSemisimple.restrict (a.ρ_mem_tameSpace σ) (a.semisimple σ)
  nilpotent := End.isNilpotent.restrict a.N_mem_tameSpace a.nilpotent
  comm σ := LinearMap.ext fun v => Subtype.ext (a.comm_apply σ v)
@[simp] theorem coe_tamePart_ρ (a : WDRep h V) (σ : Weil h) (v : a.tameSpace) :
    (a.tamePart.ρ σ v : V) = a.ρ σ v := rfl
@[simp] theorem coe_tamePart_N (a : WDRep h V) (v : a.tameSpace) :
    (a.tamePart.N v : V) = a.N v := rfl
theorem tamePart_ρ_of_wild (a : WDRep h V) {σ : Weil h} (hσ : (σ : G E Ω) ∈ Wild E A) :
    a.tamePart.ρ σ = 1 :=
  LinearMap.ext fun v => Subtype.ext (a.mem_tameSpace.mp v.2 σ hσ)
def Tame (a : WDRep h V) : Prop := ∀ σ : Weil h, (σ : G E Ω) ∈ Wild E A → a.ρ σ = 1
theorem tame_tamePart (a : WDRep h V) : a.tamePart.Tame := fun _ hσ => a.tamePart_ρ_of_wild hσ
theorem tame_iff (a : WDRep h V) : a.Tame ↔ a.tameSpace = ⊤ := by
  rw [Submodule.eq_top_iff']
  exact ⟨fun ha v => a.mem_tameSpace.mpr fun σ hσ => by rw [ha σ hσ]; rfl,
    fun ha σ hσ => LinearMap.ext fun v => a.mem_tameSpace.mp (ha v) σ hσ⟩
def tameEquiv {a : WDRep h V} {b : WDRep h V'} (e : V ≃ₗ[ℂ] V')
    (he : ∀ σ : Weil h, (σ : G E Ω) ∈ Ine (F := E) A → ∀ v, e (a.ρ σ v) = b.ρ σ (e v)) :
    a.tameSpace ≃ₗ[ℂ] b.tameSpace :=
  e.ofSubmodules _ _ (by
    ext v
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [Submodule.mem_map_equiv, e.symm_apply_apply, mem_tameSpace, mem_tameSpace]
    refine forall₂_congr fun σ hσ => ?_
    rw [← he σ (Wild_le_Ine hσ), e.injective.eq_iff])
@[simp] theorem coe_tameEquiv {a : WDRep h V} {b : WDRep h V'} (e : V ≃ₗ[ℂ] V') (he)
    (v : a.tameSpace) : (tameEquiv (a := a) (b := b) e he v : V') = e v := rfl
theorem Iso.tamePart {a : WDRep h V} {b : WDRep h V'} (hab : a.Iso b) :
    a.tamePart.Iso b.tamePart := by
  obtain ⟨e, h1, h2⟩ := hab
  exact ⟨tameEquiv e fun σ _ => h1 σ, fun σ v => Subtype.ext (h1 σ v), fun v => Subtype.ext (h2 v)⟩
theorem Tame.iso_tamePart {a : WDRep h V} (ha : a.Tame) : a.tamePart.Iso a :=
  ⟨LinearEquiv.ofTop _ (a.tame_iff.mp ha), fun _ _ => rfl, fun _ => rfl⟩
theorem tamePart_sum (a : WDRep h V) (b : WDRep h V') :
    (a.sum b).tamePart.Iso (a.tamePart.sum b.tamePart) :=
  ⟨{ toFun := fun v => (⟨v.1.1, a.mem_tameSpace.mpr fun σ hσ =>
          congrArg Prod.fst ((a.sum b).mem_tameSpace.mp v.2 σ hσ)⟩,
        ⟨v.1.2, b.mem_tameSpace.mpr fun σ hσ =>
          congrArg Prod.snd ((a.sum b).mem_tameSpace.mp v.2 σ hσ)⟩)
     map_add' := fun _ _ => rfl
     map_smul' := fun _ _ => rfl
     invFun := fun v => ⟨(v.1, v.2), (a.sum b).mem_tameSpace.mpr fun σ hσ =>
        Prod.ext (a.mem_tameSpace.mp v.1.2 σ hσ) (b.mem_tameSpace.mp v.2.2 σ hσ)⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl }, fun _ _ => rfl, fun _ => rfl⟩
theorem Tame.conj_eq_pow {a : WDRep h V} (ha : a.Tame) {γ φ : Weil h}
    (hγ : (γ : G E Ω) ∈ Ine (F := E) A) (hφ : deg φ = 1) :
    a.ρ (φ * γ * φ⁻¹) = a.ρ γ ^ normV w := by
  have h1 := ha ((γ ^ normV w)⁻¹ * (φ * γ * φ⁻¹)) (tame_relation hγ (deg_eq_one_iff.mp hφ))
  rw [← mul_inv_cancel_left (γ ^ normV w) (φ * γ * φ⁻¹), map_mul, h1, mul_one, map_pow]
theorem Tame.exists_pow_eq_one {a : WDRep h V} (ha : a.Tame) {γ : Weil h}
    (hγ : (γ : G E Ω) ∈ Ine (F := E) A) :
    ∃ n : ℕ, 0 < n ∧ n.Coprime (normV w) ∧ a.ρ γ ^ n = 1 := by
  let r := a.ρ.toHomUnits
  have hfin : IsOfFinOrder (r γ) := by
    rw [← finite_powers]
    refine Set.Finite.of_finite_image (f := Units.val) (a.smooth.finite_range.subset ?_)
      Units.val_injective.injOn
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨⟨γ, hγ⟩ ^ n, by
      simp only [map_pow, Units.val_pow_eq_pow_val]; rfl⟩
  have h1 : r (frob h) * r γ * (r (frob h))⁻¹ = r γ ^ normV w := by
    rw [← map_inv, ← map_mul, ← map_mul]
    exact Units.ext ((ha.conj_eq_pow hγ deg_frob).trans (Units.val_pow_eq_pow_val (r γ) _).symm)
  have h2 : orderOf (r γ ^ normV w) = orderOf (r γ) := by
    rw [← h1]
    exact MulEquiv.orderOf_eq (MulAut.conj (r (frob h))) (r γ)
  have hpos := hfin.orderOf_pos
  refine ⟨orderOf (r γ), hpos, ?_, ?_⟩
  · rw [hfin.orderOf_pow] at h2
    exact (Nat.div_eq_self.mp h2).resolve_left hpos.ne'
  · exact (Units.val_pow_eq_pow_val (r γ) _).symm.trans
      (congrArg Units.val (pow_orderOf_eq_one (r γ)))
theorem Tame.roots_map_pow {a : WDRep h V} (ha : a.Tame) {γ : Weil h}
    (hγ : (γ : G E Ω) ∈ Ine (F := E) A) :
    (a.ρ γ).charpoly.roots.map (· ^ normV w) = (a.ρ γ).charpoly.roots := by
  have h1 : (a.ρ γ ^ normV w).charpoly = (a.ρ γ).charpoly := by
    rw [← ha.conj_eq_pow hγ deg_frob,
      ← LinearEquiv.charpoly_conj (LinearMap.GeneralLinearGroup.toLinearEquiv
        (a.ρ.asGroupHom (frob h))) (a.ρ γ)]
    congr 1
    refine LinearMap.ext fun v => ?_
    rw [LinearEquiv.conj_apply_apply, map_mul, map_mul]
    rfl
  have h2 := GlobalTheory.CharpolyPow.roots_charpoly_pow ℂ _ (normV w)
    (LinearMap.toMatrix (finBasis ℂ V) (finBasis ℂ V) (a.ρ γ))
  rw [LinearMap.toMatrix_pow, LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix, h1] at h2
  exact h2.symm
end WDRep
section Teich
variable {g : ℕ} [Fact g.Prime]
def IsTeich (τ : Fbar g →* ℂ) : Prop := ∀ x y, x ≠ 0 → y ≠ 0 → τ x = τ y → x = y
theorem IsTeich.injective {τ : Fbar g →* ℂ} (hτ : IsTeich τ) : Function.Injective τ :=
  GlobalTheory.TameLabels.teich_injective τ hτ
theorem IsTeich.map_zero {τ : Fbar g →* ℂ} (hτ : IsTeich τ) : τ 0 = 0 :=
  GlobalTheory.TameLabels.teich_zero τ hτ
theorem IsTeich.exists_eq {τ : Fbar g →* ℂ} (hτ : IsTeich τ) {n : ℕ} (hn : 0 < n)
    (hc : n.Coprime g) {z : ℂ} (hz : z ^ n = 1) : ∃ x, τ x = z := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : Fbar g) := ⟨fun h0 =>
    (Nat.Prime.coprime_iff_not_dvd Fact.out).mp hc.symm ((CharP.cast_eq_zero_iff (Fbar g) g n).mp h0)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Fbar g) n
  obtain ⟨i, -, hi⟩ := (hζ.map_of_injective hτ.injective).eq_pow_of_pow_eq_one hz
  exact ⟨ζ ^ i, by rw [map_pow, hi]⟩
theorem eq_of_rootsBar_eq {f f' : (ZMod g)[X]} (hf : f.Monic) (hf' : f'.Monic)
    (e : rootsBar f = rootsBar f') : f = f' := by
  refine Polynomial.map_injective (algebraMap (ZMod g) (Fbar g)) (RingHom.injective _) ?_
  rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (hf.map (algebraMap (ZMod g) (Fbar g))),
    (IsAlgClosed.splits _).eq_prod_roots_of_monic (hf'.map (algebraMap (ZMod g) (Fbar g)))]
  exact congrArg (fun m : Multiset (Fbar g) => (m.map fun x => X - C x).prod) e
theorem IsTeich.existsUnique_monic {τ : Fbar g →* ℂ} (hτ : IsTeich τ) {m : Multiset ℂ}
    (h1 : ∀ z ∈ m, ∃ x, τ x = z) (h2 : m.map (· ^ g) = m) :
    ∃! f : (ZMod g)[X], f.Monic ∧ (rootsBar f).map τ = m := by
  have h3 : (m.map (Function.invFun τ)).map τ = m := by
    rw [Multiset.map_map]
    exact (Multiset.map_congr rfl fun z hz => Function.invFun_eq (h1 z hz)).trans (Multiset.map_id' m)
  obtain ⟨f, hf, hr⟩ := GlobalTheory.Compare.TeichmullerRoots.exists_monic_of_stable (m.map (Function.invFun τ)) (by
    refine Multiset.map_injective hτ.injective ?_
    rw [h3, Multiset.map_map]
    conv_rhs => rw [← h2, ← h3, Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => map_pow τ x g)
  refine ⟨f, ⟨hf, by rw [hr, h3]⟩, fun f' hf' => eq_of_rootsBar_eq hf'.1 hf ?_⟩
  exact Multiset.map_injective hτ.injective (by rw [hf'.2, hr, h3])
end Teich
namespace WD
variable {h : IsPlaceOver A w}
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
def lpTame (x : WD h) : WD h :=
  Quotient.lift (s := isoSetoid h) (fun a => mk a.2.tamePart)
    (fun _ _ hab => sound (WDRep.Iso.tamePart hab)) x
@[simp] theorem lpTame_mk (a : WDRep h V) : lpTame (mk a) = mk a.tamePart :=
  sound (iso_std a).tamePart.symm
theorem lpDim_lpTame_le (x : WD h) : lpDim (lpTame x) ≤ lpDim x := by
  induction x using ind with
  | hP n a => rw [lpTame_mk, lpDim_mk, lpDim_mk]; exact Submodule.finrank_le _
def tame (x : WD h) : Prop := lpTame x = x
theorem tame_iff_lpDim (x : WD h) : tame x ↔ lpDim (lpTame x) = lpDim x := by
  refine ⟨fun hx => congrArg lpDim hx, fun hx => ?_⟩
  induction x using ind with
  | hP n a =>
    rw [lpTame_mk, lpDim_mk, lpDim_mk] at hx
    rw [tame, lpTame_mk]
    exact sound (a.tame_iff.mpr (Submodule.eq_top_of_finrank_eq hx)).iso_tamePart
@[simp] theorem tame_mk (a : WDRep h V) : tame (mk a) ↔ a.Tame := by
  rw [tame_iff_lpDim, lpTame_mk, lpDim_mk, lpDim_mk, a.tame_iff]
  exact ⟨Submodule.eq_top_of_finrank_eq, fun e => by rw [e, finrank_top]⟩
def tameEig (x : WD h) (γ : G E Ω) : Multiset ℂ := (inePol (lpTame x) γ).roots
theorem tameEig_mk (a : WDRep h V) {γ : G E Ω} (hγ : γ ∈ Weil h) :
    tameEig (mk a) γ = (a.tamePart.ρ ⟨γ, hγ⟩).charpoly.roots := by
  rw [tameEig, lpTame_mk, inePol_of_mem _ hγ, charPol_mk]
theorem card_tameEig (x : WD h) {γ : G E Ω} (hγ : γ ∈ Weil h) :
    Multiset.card (tameEig x γ) = lpDim (lpTame x) := by
  rw [tameEig, inePol_of_mem _ hγ]; exact card_eig _ _
theorem tameEig_lpSum (x y : WD h) {γ : G E Ω} (hγ : γ ∈ Weil h) :
    tameEig (lpSum x y) γ = tameEig x γ + tameEig y γ := by
  induction x using ind with
  | hP n a =>
    induction y using ind with
    | hP m b =>
      rw [lpSum_mk, tameEig_mk _ hγ, tameEig_mk _ hγ, tameEig_mk _ hγ,
        (a.tamePart_sum b).charpoly_eq, WDRep.sum_ρ, LinearMap.charpoly_prodMap,
        roots_mul ((LinearMap.charpoly_monic _).mul (LinearMap.charpoly_monic _)).ne_zero]
theorem exists_pow_tameEig (x : WD h) {γ : G E Ω} (hγ : γ ∈ Ine (F := E) A) :
    ∃ n : ℕ, 0 < n ∧ n.Coprime (normV w) ∧ ∀ z ∈ tameEig x γ, z ^ n = 1 := by
  induction x using ind with
  | hP m a =>
    obtain ⟨n, h0, hc, hn⟩ := a.tame_tamePart.exists_pow_eq_one (γ := ⟨γ, Ine_le_Weil h hγ⟩) hγ
    refine ⟨n, h0, hc, fun z hz => ?_⟩
    rw [tameEig_mk _ (Ine_le_Weil h hγ), mem_roots (LinearMap.charpoly_monic _).ne_zero,
      ← End.hasEigenvalue_iff_isRoot_charpoly] at hz
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    have h1 := hv.pow_apply n
    rw [hn, End.one_apply] at h1
    exact smul_left_injective ℂ hv.2 (h1.symm.trans (one_smul ℂ v).symm)
theorem tameEig_map_pow (x : WD h) {γ : G E Ω} (hγ : γ ∈ Ine (F := E) A) :
    (tameEig x γ).map (· ^ normV w) = tameEig x γ := by
  induction x using ind with
  | hP m a =>
    rw [tameEig_mk _ (Ine_le_Weil h hγ)]
    exact a.tame_tamePart.roots_map_pow hγ
end WD
variable {g : ℕ} [Fact g.Prime]
variable (A w) in

def TeichmullerInertiaLabelCondition (τ : Fbar g →* ℂ) (γ : G E Ω) : Prop :=
  normV w = g ∧ γ ∈ Ine (F := E) A ∧ IsTeich τ
omit [IsAlgClosure E Ω] in

theorem TeichmullerInertiaLabelCondition.of_tameGenAt {τ : Fbar g →* ℂ} {γ : G E Ω} (hw : normV w = g)
    (hγ : TameGenAt A γ) (hτ : ∀ x y, x ≠ 0 → y ≠ 0 → τ x = τ y → x = y) : TeichmullerInertiaLabelCondition A w τ γ :=
  ⟨hw, hγ.1, hτ⟩
namespace WD
variable {h : IsPlaceOver A w} {τ : Fbar g →* ℂ} {γ : G E Ω}
variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
theorem existsUnique_lab (H : TeichmullerInertiaLabelCondition A w τ γ) (x : WD h) :
    ∃! f : (ZMod g)[X], f.Monic ∧ (rootsBar f).map τ = tameEig x γ := by
  obtain ⟨n, h0, hc, hn⟩ := exists_pow_tameEig x H.2.1
  have h2 := tameEig_map_pow x H.2.1
  rw [H.1] at hc h2
  exact H.2.2.existsUnique_monic (fun z hz => H.2.2.exists_eq h0 hc (hn z hz)) h2
open Classical in

def lab (τ : Fbar g →* ℂ) (γ : G E Ω) (x : WD h) : (ZMod g)[X] :=
  if H : TeichmullerInertiaLabelCondition A w τ γ then (existsUnique_lab H x).choose else 1
theorem lab_of_not (H : ¬ TeichmullerInertiaLabelCondition A w τ γ) (x : WD h) : lab τ γ x = 1 := dif_neg H
theorem lab_monic (τ : Fbar g →* ℂ) (γ : G E Ω) (x : WD h) : (lab τ γ x).Monic := by
  unfold lab
  split_ifs with H
  · exact (existsUnique_lab H x).choose_spec.1.1
  · exact monic_one
theorem map_rootsBar_lab (H : TeichmullerInertiaLabelCondition A w τ γ) (x : WD h) :
    (rootsBar (lab τ γ x)).map τ = tameEig x γ := by
  rw [lab, dif_pos H]
  exact (existsUnique_lab H x).choose_spec.1.2
theorem lab_eq_iff (H : TeichmullerInertiaLabelCondition A w τ γ) (x : WD h) {f : (ZMod g)[X]} :
    lab τ γ x = f ↔ f.Monic ∧ (rootsBar f).map τ = tameEig x γ :=
  ⟨fun e => e ▸ ⟨lab_monic τ γ x, map_rootsBar_lab H x⟩,
    fun hf => (existsUnique_lab H x).unique ⟨lab_monic τ γ x, map_rootsBar_lab H x⟩ hf⟩
theorem inePol_lpTame (H : TeichmullerInertiaLabelCondition A w τ γ) (x : WD h) :
    inePol (lpTame x) γ = ((rootsBar (lab τ γ x)).map fun y => X - C (τ y)).prod := by
  have h1 := map_rootsBar_lab H x
  rw [tameEig, inePol_of_mem _ (Ine_le_Weil h H.2.1)] at h1
  rw [inePol_of_mem _ (Ine_le_Weil h H.2.1), charPol_eq_prod, eig, ← h1, Multiset.map_map]
  rfl
theorem natDegree_lab (H : TeichmullerInertiaLabelCondition A w τ γ) (x : WD h) :
    (lab τ γ x).natDegree = lpDim (lpTame x) := by
  rw [← GlobalTheory.TameLabels.card_rootsBar, ← card_tameEig x (Ine_le_Weil h H.2.1),
    ← map_rootsBar_lab H x, Multiset.card_map]
theorem natDegree_lab_le (τ : Fbar g →* ℂ) (γ : G E Ω) (x : WD h) :
    (lab τ γ x).natDegree ≤ lpDim x := by
  by_cases H : TeichmullerInertiaLabelCondition A w τ γ
  · rw [natDegree_lab H]; exact lpDim_lpTame_le x
  · rw [lab_of_not H, natDegree_one]; exact Nat.zero_le _
theorem natDegree_lab_eq_iff (H : TeichmullerInertiaLabelCondition A w τ γ) (x : WD h) :
    (lab τ γ x).natDegree = lpDim x ↔ tame x := by
  rw [natDegree_lab H, tame_iff_lpDim]
theorem tame_of_natDegree_lab {x : WD h} (hx : (lab τ γ x).natDegree = lpDim x) : tame x := by
  by_cases H : TeichmullerInertiaLabelCondition A w τ γ
  · exact (natDegree_lab_eq_iff H x).mp hx
  · rw [lab_of_not H, natDegree_one] at hx
    have := lpDim_lpTame_le x
    rw [tame_iff_lpDim]; omega
theorem inePol_eq_of_natDegree_lab (τ : Fbar g →* ℂ) (γ : G E Ω) (x : WD h)
    (hx : (lab τ γ x).natDegree = lpDim x) :
    inePol x γ = ((rootsBar (lab τ γ x)).map fun y => X - C (τ y)).prod := by
  by_cases H : TeichmullerInertiaLabelCondition A w τ γ
  · rw [← inePol_lpTame H x, show lpTame x = x from tame_of_natDegree_lab hx]
  · rw [lab_of_not H, natDegree_one] at hx
    have h1 : rootsBar (1 : (ZMod g)[X]) = 0 := by simp [rootsBar]
    rw [lab_of_not H, h1, Multiset.map_zero, Multiset.prod_zero]
    by_cases hγ : γ ∈ Weil h
    · rw [inePol_of_mem _ hγ]
      exact (charPol_monic x _).natDegree_eq_zero.mp ((charPol_natDegree x _).trans hx.symm)
    · exact inePol_of_not_mem x hγ
theorem lab_of_lpDim_eq_zero (τ : Fbar g →* ℂ) (γ : G E Ω) {x : WD h} (hx : lpDim x = 0) :
    lab τ γ x = 1 :=
  (lab_monic τ γ x).natDegree_eq_zero.mp (Nat.le_zero.mp (hx ▸ natDegree_lab_le τ γ x))
@[simp] theorem lab_lpZero (τ : Fbar g →* ℂ) (γ : G E Ω) : lab τ γ (lpZero h) = 1 :=
  lab_of_lpDim_eq_zero τ γ (by simp [lpZero])
theorem lab_lpSum (τ : Fbar g →* ℂ) (γ : G E Ω) (x y : WD h) :
    lab τ γ (lpSum x y) = lab τ γ x * lab τ γ y := by
  by_cases H : TeichmullerInertiaLabelCondition A w τ γ
  · have hm := (lab_monic τ γ x).mul (lab_monic τ γ y)
    rw [lab_eq_iff H, GlobalTheory.TameLabels.rootsBar_mul hm.ne_zero, Multiset.map_add, map_rootsBar_lab H,
      map_rootsBar_lab H, tameEig_lpSum _ _ (Ine_le_Weil h H.2.1)]
    exact ⟨hm, rfl⟩
  · simp [lab_of_not H]
theorem lab_eq_iff_of_tame (H : TeichmullerInertiaLabelCondition A w τ γ) {x : WD h} (hx : tame x) {f : (ZMod g)[X]} :
    lab τ γ x = f ↔ f.Monic ∧ (rootsBar f).map τ = (inePol x γ).roots := by
  rw [lab_eq_iff H, tameEig, show lpTame x = x from hx]
theorem rootsBar_X_sub_C_pow (c : ZMod g) (n : ℕ) :
    rootsBar ((X - C c) ^ n) = n • {algebraMap (ZMod g) (Fbar g) c} := by
  rw [rootsBar, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, roots_pow, roots_X_sub_C]
theorem lab_mk_of_trivial (H : TeichmullerInertiaLabelCondition A w τ γ) (a : WDRep h V)
    (ha : ∀ σ : Ine (F := E) A, a.ρ (ineIncl h σ) = 1) :
    lab τ γ (mk a) = (X - 1) ^ finrank ℂ V := by
  rw [lab_eq_iff_of_tame H ((tame_mk a).mpr fun σ hσ => ha ⟨σ, Wild_le_Ine hσ⟩), ← C_1,
    rootsBar_X_sub_C_pow, inePol_of_mem_Ine _ H.2.1, charPol_mk, ha, LinearMap.charpoly_one, ← C_1,
    roots_pow, roots_X_sub_C]
  exact ⟨(monic_X_sub_C _).pow _, by simp [Multiset.map_nsmul]⟩
theorem lab_lpSp (H : TeichmullerInertiaLabelCondition A w τ γ) (n : ℕ) : lab τ γ (lpSp h n) = (X - 1) ^ n := by
  rw [lpSp, lab_mk_of_trivial H (WDRep.sp h n) (WDRep.unr_diag (WDRep.spEig w n)).2]
  simp
theorem lab_lpOfChar_eq_iff (H : TeichmullerInertiaLabelCondition A w τ γ) {χ : Weil h →* ℂˣ} (hχ : IsSmooth χ)
    (ht : ∀ σ : Weil h, (σ : G E Ω) ∈ Wild E A → χ σ = 1) (c : ZMod g) :
    lab τ γ (lpOfChar h χ hχ) = X - C c ↔
      τ (algebraMap (ZMod g) (Fbar g) c) = χ ⟨γ, Ine_le_Weil h H.2.1⟩ := by
  have h1 : tame (lpOfChar h χ hχ) := (tame_mk _).mpr fun σ hσ =>
    LinearMap.ext fun v => funext fun i => by simp [ht σ hσ]
  have h2 := rootsBar_X_sub_C_pow c 1
  rw [pow_one, one_nsmul] at h2
  rw [lab_eq_iff_of_tame H h1, h2, inePol_of_mem _ (Ine_le_Weil h H.2.1), lpOfChar, charPol_mk,
    WDRep.ofChars_ρ, charpoly_diagEnd, Fin.prod_univ_one, roots_X_sub_C, Multiset.map_singleton,
    Multiset.singleton_inj]
  exact and_iff_right (monic_X_sub_C c)
end WD
theorem exists_tameInertiaSetting (h : IsPlaceOver A w) (hw : normV w = g) :
    ∃ (τ : Fbar g →* ℂ) (γ : G E Ω), TameGenAt A γ ∧ TeichmullerInertiaLabelCondition A w τ γ := by
  obtain ⟨γ, hγ⟩ := GlobalTheory.MemTame.exists_tameGenAt E Ω w A h
  obtain ⟨τ, hτ⟩ := (GlobalTheory.MemN.exists_teichmuller_maps g Fact.out).1
  exact ⟨τ, γ, hγ, .of_tameGenAt hw hγ hτ⟩
theorem exists_normV_eq (g : ℕ) (hg : g.Prime) : ∃ v : HeightOneSpectrum (𝓞 ℚ), normV v = g := by
  obtain ⟨p, hp⟩ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).surjective ⟨g, hg⟩
  have hp' : Rat.HeightOneSpectrum.natGenerator p = g := congrArg Subtype.val hp
  have e := Ideal.quotientEquiv p.asIdeal _ (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))
    (Rat.HeightOneSpectrum.span_natGenerator p)
  refine ⟨p, ?_⟩
  rw [normV, Nat.card_congr e.toEquiv, hp']
  simpa using Nat.card_congr (Int.quotientSpanNatEquivZMod g).toEquiv
open Classical in

def sqrtChar (h : IsPlaceOver A w) {x : Ω} {a : E} (hx : x ^ 2 = algebraMap E Ω a) :
    Weil h →* ℂˣ :=
  MonoidHom.mk' (fun σ => if (σ : G E Ω) x = x then 1 else -1) fun σ σ' => by
    have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
    have key : ∀ u : G E Ω, u x = x ∨ u x = -x := fun u =>
      sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hx, AlgEquiv.commutes])
    rcases eq_or_ne x 0 with rfl | h0
    · simp
    have hne : -x ≠ x := fun e => h0 (CharZero.neg_eq_self_iff.mp e)
    rcases key σ with h1 | h1 <;> rcases key σ' with h2 | h2 <;> simp [h1, h2, hne]
example (K : Type) [Field K] [Algebra ℚ K] [IsAlgClosure ℚ K] :
    ∃ (v : HeightOneSpectrum (𝓞 ℚ)) (B : ValuationSubring K)
      (hB : IsPlaceOver B v) (τ : Fbar g →* ℂ) (γ : G ℚ K), TameGenAt B γ ∧
      WD.lab τ γ (WD.lpSum (WD.lpSp hB 2) (WD.lpSp hB 1)) = (X - 1) ^ 3 := by
  obtain ⟨v, hv⟩ := exists_normV_eq g Fact.out
  have hB := isPlaceOver_placeOf K v
  obtain ⟨τ, γ, hγ, H⟩ := exists_tameInertiaSetting hB hv
  exact ⟨v, _, hB, τ, γ, hγ, by rw [WD.lab_lpSum, WD.lab_lpSp H, WD.lab_lpSp H, ← pow_add]⟩
example {h : IsPlaceOver A w} {τ : Fbar g →* ℂ} {γ : G E Ω} (H : TeichmullerInertiaLabelCondition A w τ γ)
    {χ : Weil h →* ℂˣ} (hχ : IsSmooth χ) (ht : ∀ σ : Weil h, (σ : G E Ω) ∈ Wild E A → χ σ = 1)
    (c : ZMod g) (hc : (χ ⟨γ, Ine_le_Weil h H.2.1⟩ : ℂ) = τ (algebraMap _ _ c)) :
    WD.lab τ γ (WD.lpOfChar h χ hχ) = X - C c :=
  (WD.lab_lpOfChar_eq_iff H hχ ht c).mpr hc.symm
example (p : ℕ) (hp : p.Prime) (h : IsPlaceOver A w) (τ : Fb p hp →* ℂ) (γ : G E Ω) (x : WD h) :
    haveI : Fact p.Prime := ⟨hp⟩
    (WD.lab τ γ x).natDegree = x.lpDim →
      x.inePol γ = ((rootsBar (WD.lab τ γ x)).map fun y => X - C (τ y)).prod :=
  haveI : Fact p.Prime := ⟨hp⟩
  WD.inePol_eq_of_natDegree_lab τ γ x
end GlobalTheory.WeilDeligne


