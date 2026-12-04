-- Prove2me | solution 1 for GlobalTheory.BigInt.exists_integers_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:21:30.336116+00:00
-- url     : https://prove2.me/submissions/b98552ae-0e7c-4430-8294-d5e936fcae2b

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_bf.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqZpowOfMemMaxUnramifiedSubfield
import Definitions.hex_06.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResEqIff
import Definitions.hex_6c.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormPowSubPowLe
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
import Theorems.hex_11.hex_8c.Thm_GlobalTheory_BigInt_norm_le_one_of_root
import Theorems.hex_3b.hex_e1.Thm_GlobalTheory_BigInt_mem_ints
import Theorems.hex_39.hex_03.Thm_GlobalTheory_BigInt_div_mem_ints
import Theorems.hex_e7.hex_42.Thm_GlobalTheory_BigInt_isDVR
import Theorems.hex_06.hex_74.Thm_GlobalTheory_BigInt_isAdic
import Theorems.hex_1c.hex_9b.Thm_GlobalTheory_BigInt_isAlgClosed_res
import Theorems.hex_5e.hex_89.Thm_GlobalTheory_BigInt_coe_ints_closure
import Theorems.hex_57.hex_0e.Thm_GlobalTheory_BigInt_exists_unif
import Theorems.hex_b2.hex_ea.Thm_GlobalTheory_BigInt_mem_img
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_bf.hex_c7.Thm_GlobalTheory_MemLoc_FrobLaws_exists_root
import Theorems.hex_27.hex_97.Thm_GlobalTheory_NormEvalSubBound_norm_le_one_of_root
import Theorems.hex_81.hex_e1.Thm_GlobalTheory_ResidueRoot_exists_root
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_a3.hex_32.Thm_GlobalTheory_UnramValue_norm_algebraMap_int
import Theorems.hex_99.hex_2a.Thm_GlobalTheory_UnramValue_norm_le_one
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
noncomputable section
open GlobalTheory GlobalTheory.BigInt
variable {l : ℕ} [Fact l.Prime]
open Loc
namespace GlobalTheory.BigInt
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (LL : Loc.FinExt l), ∃ (O : Subring ℂ_[l]) (_ : IsDiscreteValuationRing ↥O), (∀ x : ↥(Loc.OL LL), (((x : ↥LL.1) : Loc.Om l) : ℂ_[l]) ∈ O) ∧ (∀ x ∈ O, ‖x‖ ≤ 1) ∧ (∀ x ∈ O, ∀ y ∈ O, ‖x‖ ≤ ‖y‖ → x / y ∈ O) ∧ IsAlgClosed (IsLocalRing.ResidueField ↥O) ∧ IsAdicComplete (IsLocalRing.maximalIdeal ↥O) ↥O ∧ IsAdic (IsLocalRing.maximalIdeal ↥O) ∧ (O : Set ℂ_[l]) = closure ((fun y : Loc.Om l => (y : ℂ_[l])) '' {y | y ∈ LL.1 ⊔ Loc.MaximalUnramifiedExtension l ∧ ‖y‖ ≤ 1}) := by
  intro l _ LL
  let F : Subfield ℂ_[l] := (img LL).topologicalClosure
  have hle : ∀ y ∈ LL.1 ⊔ MaximalUnramifiedExtension l, (y : ℂ_[l]) ∈ F := fun y hy =>
    (img LL).le_topologicalClosure (mem_img.2 ⟨y, hy, rfl⟩)
  obtain ⟨π, hπ, h0, h1, hmax⟩ := exists_unif LL
  have h1' : ‖(π : ℂ_[l])‖ < 1 := by rwa [PadicComplex.norm_extends]
  let π' : ints F := ⟨π, mem_ints.2 ⟨hle π hπ, h1'.le⟩⟩
  have h0' : (π' : ℂ_[l]) ≠ 0 := by
    rw [← norm_ne_zero_iff]
    change ‖(π : ℂ_[l])‖ ≠ 0
    rwa [PadicComplex.norm_extends, norm_ne_zero_iff]
  have hmax' : ∀ y ∈ F, ‖y‖ < 1 → ‖y‖ ≤ ‖(π' : ℂ_[l])‖ := by
    intro y hy hy1
    have hc : IsClosed {y : ℂ_[l] | ‖y‖ ≤ ‖(π : ℂ_[l])‖ ∨ 1 ≤ ‖y‖} :=
      (isClosed_le continuous_norm continuous_const).union
        (isClosed_le continuous_const continuous_norm)
    have := closure_minimal (s := (img LL : Set ℂ_[l])) (by
      rintro _ ⟨z, hz, rfl⟩
      change ‖(z : ℂ_[l])‖ ≤ ‖(π : ℂ_[l])‖ ∨ 1 ≤ ‖(z : ℂ_[l])‖
      simp only [PadicComplex.norm_extends]
      rcases lt_or_ge ‖z‖ 1 with h | h
      · exact Or.inl (hmax z hz h)
      · exact Or.inr h) hc hy
    exact this.resolve_right (not_le.2 hy1)
  haveI hdvr : IsDiscreteValuationRing (ints F) := isDVR (π := π') h0' h1' hmax'
  have had := isAdic (π := π') h0' h1' hmax'
  refine ⟨ints F, hdvr, fun x => mem_ints.2 ⟨hle _ (le_sup_left (a := LL.1) x.1.2), ?_⟩,
    fun x hx => (mem_ints.1 hx).2,
    fun x hx y hy h => div_mem_ints (mem_ints.1 hx).1 (mem_ints.1 hy).1 h,
    isAlgClosed_res fun x hx => ?_, ?_, had, ?_⟩
  · rw [PadicComplex.norm_extends]
    have hint : IsIntegral ℤ_[l] ((x : ↥LL.1) : Om l) :=
      (show IsIntegral ℤ_[l] (x : ↥LL.1) from x.2).map (LL.1.val.restrictScalars ℤ_[l])
    obtain ⟨q, hq, hx⟩ := hint
    exact norm_le_one_of_root _ (fun r => by
      rw [GlobalTheory.UnramValue.norm_algebraMap_int]; exact r.norm_le_one) hq hx
  · rcases hx.lt_or_eq with h | h
    · exact ⟨0, zero_mem _, by simpa using h⟩
    obtain ⟨y, hy⟩ := (UniformSpace.Completion.denseRange_coe (α := Om l)).exists_dist_lt x one_pos
    rw [dist_eq_norm] at hy
    have hy1 : ‖y‖ = 1 := by
      have e : (y : ℂ_[l]) = x + -(x - y) := by ring
      rw [← PadicComplex.norm_extends, e,
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_neg, h]; exact hy.ne'),
        norm_neg, h, max_eq_left hy.le]
    obtain ⟨ζ, m, hm, hlm, hζ, hn⟩ := GlobalTheory.MemLoc.FrobLaws.exists_root y hy1
    have hK : ζ ∈ MaximalUnramifiedExtension l := IntermediateField.subset_adjoin _ _ ⟨m, hm, hlm, hζ⟩
    refine ⟨ζ, hle ζ (le_sup_right (a := LL.1) hK), ?_⟩
    have e : x - (ζ : ℂ_[l]) = (x - y) + ((y - ζ : Om l) : ℂ_[l]) := by
      rw [UniformSpace.Completion.coe_sub]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hy ?_)
    rwa [PadicComplex.norm_extends]
  · refine had.isAdicComplete_iff.2 ⟨?_, inferInstance⟩
    have : IsClosed (ints F : Set ℂ_[l]) := by rw [coe_ints_closure]; exact isClosed_closure
    exact this.completeSpace_coe
  · rw [coe_ints_closure]
    congr 1
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h⟩
      exact ⟨y, ⟨hy, by rw [← PadicComplex.norm_extends]; exact h⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h⟩, rfl⟩
      exact ⟨mem_img.2 ⟨y, hy, rfl⟩, by simpa using h⟩
end GlobalTheory.BigInt
