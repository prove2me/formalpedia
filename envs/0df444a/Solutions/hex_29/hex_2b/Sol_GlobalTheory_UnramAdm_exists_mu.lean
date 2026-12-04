-- Prove2me | solution 1 for GlobalTheory.UnramAdm.exists_mu
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:15:17.596898+00:00
-- url     : https://prove2.me/submissions/7987bcf1-b1fd-4259-abc4-e68be19e1078

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_03.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusGenDegreeHomToZl
import Definitions.hex_4b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleClassesPropsOfFlatCoefficient
import Definitions.hex_8c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleQuotientOfFullRepresentation
import Theorems.hex_81.hex_02.Thm_GlobalTheory_UnramAdm_exists_char
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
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
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped LaurentSeries PowerSeries TensorProduct Pointwise
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open ReciprocityTheory.Def (Z1 H1 H2)
noncomputable section
open GlobalTheory GlobalTheory.UnramAdm
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.UnramAdm
theorem _root_.solution {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (I : Subgroup G) (F : G)
    (ν : G →* Multiplicative ℤ_[l]) (hν : Continuous ν) (hI : ∀ σ ∈ I, ν σ = 1) (hF : ν F = Multiplicative.ofAdd 1)
    (hG : (Subgroup.closure (insert F (I : Set G))).topologicalClosure = ⊤) (a : ℕ) (ha : 1 ≤ a)
    {O LL : Type} [CommRing O] [Field LL] [Algebra O LL] [Algebra ℤ_[l] O] [TopologicalSpace LL]
    (hcont : Continuous fun x : ℤ_[l] => algebraMap O LL (algebraMap ℤ_[l] O x))
    {M : Type} [AddCommGroup M] [Module O M] (hM : ∀ m : M, ((l : ℕ) : O) ^ a • m = 0) (z : G → M)
    (hz : IsLocallyConstant z) (hm : ∀ g h, z (g * h) = z g + z h) (hzI : ∀ g ∈ I, z g = 0) :
    ∃ (μ : G →* Oˣ) (w : G → O), (Continuous fun g => algebraMap O LL (μ g)) ∧ (∀ σ ∈ I, μ σ = 1) ∧
      (∀ g, (μ g : O) = 1 + ((l : ℕ) : O) ^ a * w g) ∧ ∀ g, z g = w g • z F := by
  obtain ⟨κ, w, hκ, hw, hw1⟩ := exists_char (l := l) a ha
  have h0 : (l : ℤ_[l]) ^ a ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : l.Prime).ne_zero)
  have hcong : ∀ x y : ℤ_[l], (l : ℤ_[l]) ^ a ∣ x - y → algebraMap ℤ_[l] O x • z F = algebraMap ℤ_[l] O y • z F := by
    rintro x y ⟨d, hd⟩
    rw [← sub_eq_zero, ← sub_smul, ← map_sub, hd, map_mul, map_pow, map_natCast, mul_smul, hM]
  refine ⟨((algebraMap ℤ_[l] O : ℤ_[l] →* O).comp (κ.comp ν)).toHomUnits, fun g => algebraMap ℤ_[l] O (w (ν g)),
    hcont.comp (hκ.comp hν), fun σ hσ => Units.ext ?_, fun g => ?_, ?_⟩
  · change algebraMap ℤ_[l] O (κ (ν σ)) = 1
    rw [hI σ hσ, map_one, map_one]
  · change algebraMap ℤ_[l] O (κ (ν g)) = _
    rw [hw]; simp
  have hf : IsLocallyConstant fun g => algebraMap ℤ_[l] O (w (ν g)) • z F := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro g
    have h1 : ∀ᶠ h in nhds g, κ (ν h) ∈ Metric.ball (κ (ν g)) ((l : ℝ) ^ (-((a + a : ℕ) : ℤ))) :=
      (hκ.comp hν).continuousAt.eventually (Metric.ball_mem_nhds _
        (zpow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _))
    refine h1.mono fun h hh => hcong _ _ ?_
    have h2 := (mem_ball_iff_norm.mp hh).le
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton, hw, hw, pow_add, add_sub_add_left_eq_sub,
      ← mul_sub] at h2
    exact (mul_dvd_mul_iff_left h0).mp h2
  let z₁ : G →* Multiplicative M := MonoidHom.mk' (fun g => Multiplicative.ofAdd (z g)) fun g h => congrArg _ (hm g h)
  let z₂ : G →* Multiplicative M := MonoidHom.mk'
    (fun g => Multiplicative.ofAdd (algebraMap ℤ_[l] O (w (ν g)) • z F)) fun g h => by
      rw [← ofAdd_add, ← add_smul, ← map_add]
      refine congrArg _ (hcong _ _ ⟨w (ν g) * w (ν h), mul_left_cancel₀ h0 ?_⟩)
      have := map_mul κ (ν g) (ν h)
      rw [← map_mul, hw, hw, hw] at this
      linear_combination this
  have hle : (Subgroup.closure (insert F (I : Set G))).topologicalClosure ≤ z₁.eqLocus z₂ := by
    refine Subgroup.topologicalClosure_minimal _ ?_ ?_
    · rw [Subgroup.closure_le]
      rintro g (rfl | hg)
      · change Multiplicative.ofAdd (z g) = Multiplicative.ofAdd (algebraMap ℤ_[l] O (w (ν g)) • z g)
        rw [hF, hw1, map_one, one_smul]
      · have : z₂ g = z₂ 1 := by
          change Multiplicative.ofAdd (algebraMap ℤ_[l] O (w (ν g)) • z F) =
            Multiplicative.ofAdd (algebraMap ℤ_[l] O (w (ν 1)) • z F)
          rw [hI g hg, map_one]
        change z₁ g = z₂ g
        rw [this, map_one]
        exact hzI g hg
    · have := ((hz.prodMk hf).comp fun p => p.1 = p.2).isClosed_fiber True
      convert this using 1
      ext g
      simp only [Function.comp, eq_iff_iff, iff_true, Set.mem_ofPred_eq]
      rfl
  intro g
  rw [hG] at hle
  exact hle (Subgroup.mem_top g)
end GlobalTheory.UnramAdm
