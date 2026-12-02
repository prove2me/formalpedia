-- Prove2me | solution 1 for UpperTheory.Lit.Bur.KShift.kTypeShift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:15:34.103083+00:00
-- url     : https://prove2.me/submissions/04025c46-ebcc-4c31-a817-35605d6fa328

import Mathlib
import Definitions.hex_17.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_NsqEqRnSq
import Definitions.hex_04.hex_af.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_DiscreteSeriesCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_08.hex_2e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_WeightsCompactStabilizer
import Definitions.hex_63.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_KShift
import Theorems.hex_04.hex_5d.Thm_UpperTheory_Lit_Bur_KShift_kUnit_of
import Theorems.hex_33.hex_f5.Thm_UpperTheory_Lit_Bur_KShift_apply_mem_nbr
import Theorems.hex_92.hex_8c.Thm_UpperTheory_Lit_Bur_KShift_nbr_finite
import Theorems.hex_45.hex_0f.Thm_UpperTheory_Lit_Bur_KShift_nbr_stab
import Theorems.hex_1a.hex_f5.Thm_UpperTheory_Lit_Bur_KShift_weight_shift
import Theorems.hex_b0.hex_cc.Thm_UpperTheory_Lit_Bur_KShift_nsq_root_le
import Theorems.hex_8c.hex_0c.Thm_UpperTheory_Lit_Bur_KShift_le_of_highest
import Theorems.hex_97.hex_e4.Thm_UpperTheory_Lit_Bur_KShift_kType_of_highest
import Theorems.hex_da.hex_af.Thm_UpperTheory_Lit_Bur_KShift_comap_kStab
import Theorems.hex_9a.hex_76.Thm_CompanionTheory_D_DSIC_hHWofType
import Theorems.hex_61.hex_75.Thm_CompanionTheory_D_DSIC_hSmMod
import Theorems.hex_7b.hex_69.Thm_CompanionTheory_D_DSIC_hStabLink
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_49.hex_81.Thm_CompanionTheory_D_gk_HwAlg_word_cons
import Theorems.hex_db.hex_2f.Thm_CompanionTheory_D_gk_HwAlg_word_nil
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_f1.hex_24.Thm_CompanionTheory_D_gk_admitted_kFin_mem_smoothVecs
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_4a.hex_08.Thm_GlobalTheory_CompanionTheory_KLowSpan_kLowSpan_le
import Theorems.hex_53.hex_3f.Thm_GlobalTheory_CompanionTheory_KLowSpan_kself_mem
import Theorems.hex_2c.hex_29.Thm_GlobalTheory_CompanionTheory_KLowSpan_kstab_kLowSpan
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
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_cons
attribute [local simp] CompanionTheory.D.gk.HwAlg.word_nil
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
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
open scoped InnerProductSpace
open Formalism.REAL (GlRel IsUnitary KHighest IsWeight)
open CompanionTheory.D.DSIC (KRel KUnit KStab)
open CompanionTheory.D.gk.HwAlg (word word_nil word_cons)
open GlobalTheory.CompanionTheory.KLowSpan (kLowSpan KLower)
open PI.UpqRep (root)
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.KShift
variable {n : ℕ} {ε : Fin n → Bool}
open CompanionTheory.D.DSIC (hHWofType hStabLink hSmMod)
open PI.UpqRep (IsKTypeOf)
namespace UpperTheory.Lit.Bur.KShift
theorem _root_.solution : Formalism.L2.S.S7.CasimirNormBounds.KTypeShift := by
  intro n ε lam H _ _ σ _ hds μ S hS a ha X hX
  obtain ⟨hc, -, hσ, hirr, -⟩ := hds
  haveI := hc
  obtain ⟨Sm, E, hM⟩ := hSmMod n ε H σ hσ
  have hgl := hM.gl
  have hun := kUnit_of hM.unit
  have hsm : ∀ (ν : Fin n → ℝ) (S' : Submodule ℂ H), IsKTypeOf ε σ ν S' → S' ≤ Sm :=
    fun ν S' h v hv =>
      (hM.mem v).2 (CompanionTheory.D.gk.admitted.kFin_mem_smoothVecs n ε H σ hσ hirr v ⟨S', h.1, hv, h.2.1⟩)
  have hSle := hsm μ S hS
  obtain ⟨v, hv0, hvS, hvh⟩ := hHWofType n ε H σ Sm E hσ hM μ S hS hSle
  have hAst : KStab ε E (kLowSpan ε E v) :=
    GlobalTheory.CompanionTheory.KLowSpan.kstab_kLowSpan (fun a b c d _ _ => hgl a b c d) hvh
  have hUst := comap_kStab hσ hM hS.1 hS.2.1 hSle
  have hAU : kLowSpan ε E v ≤ S.comap Sm.subtype := GlobalTheory.CompanionTheory.KLowSpan.kLowSpan_le hUst hvS
  have hUfin : FiniteDimensional ℂ (S.comap Sm.subtype) :=
    haveI := hS.1
    (Submodule.comapSubtypeEquivOfLe hSle).symm.finiteDimensional
  haveI hAfin : FiniteDimensional ℂ (kLowSpan ε E v) := Submodule.finiteDimensional_of_le hAU
  have hAmap : (kLowSpan ε E v).map Sm.subtype = S := by
    have hle : (kLowSpan ε E v).map Sm.subtype ≤ S := Submodule.map_le_iff_le_comap.2 hAU
    rcases hS.2.2.1 _ hle ((hStabLink n ε H σ Sm E hσ hM _ hAfin).1 hAst) with h | h
    · exfalso
      have hmem : (v : H) ∈ (kLowSpan ε E v).map Sm.subtype :=
        ⟨v, GlobalTheory.CompanionTheory.KLowSpan.kself_mem, rfl⟩
      rw [h] at hmem
      exact hv0 (Subtype.ext (by simpa using hmem))
    · exact h
  let M : Submodule ℂ Sm := sSup {L | ∃ (S' : Submodule ℂ H) (μ' : Fin n → ℝ),
    IsKTypeOf ε σ μ' S' ∧ Formalism.REAL.nsq (μ' - μ) ≤ 2 ∧ L = S'.comap Sm.subtype}
  have hMst : KStab ε E M := by
    intro c d he y hy
    have hle : M ≤ M.comap (E c d) := by
      refine sSup_le ?_
      rintro _ ⟨S', μ', h1, h2, rfl⟩ z hz
      exact (le_sSup ⟨S', μ', h1, h2, rfl⟩ : S'.comap Sm.subtype ≤ M)
        (comap_kStab hσ hM h1.1 h1.2.1 (hsm _ _ h1) c d he z hz)
    exact hle hy
  haveI : FiniteDimensional ℂ (nbr E (kLowSpan ε E v)) := nbr_finite _
  have hTM : nbr E (kLowSpan ε E v) ≤ M := by
    refine le_of_highest hgl hun (nbr_stab hgl hAst) hMst ?_
    intro Q hQT hQf hQ ν x hxQ hx0 hx
    obtain ⟨L, hxL, hL⟩ := kType_of_highest hσ hM hx0 hx hQf hQ hxQ
    have hnsq : Formalism.REAL.nsq (ν - μ) ≤ 2 := by
      rcases weight_shift hgl hun hvh.1 hx hx0 (hQT hxQ) with rfl | ⟨a, b, rfl⟩
      · simp [Formalism.REAL.nsq, Formalism.REAL.dot]
      · simpa using nsq_root_le a b
    exact (le_sSup ⟨_, ν, hL, hnsq, rfl⟩ : (L.map Sm.subtype).comap Sm.subtype ≤ M) ⟨x, hxL, rfl⟩
  have haA : (⟨a, hSle ha⟩ : Sm) ∈ kLowSpan ε E v := by
    have hmem : a ∈ (kLowSpan ε E v).map Sm.subtype := by rw [hAmap]; exact ha
    obtain ⟨y, hy, rfl⟩ := hmem
    exact hy
  refine ⟨_, hM.real X hX ⟨a, hSle ha⟩, ?_⟩
  have hMH : M.map Sm.subtype ≤ sSup {S' : Submodule ℂ H | ∃ μ', Formalism.MainNotions.S.IsKTypeOf ε σ μ' S' ∧
      Formalism.REAL.nsq (μ' - μ) ≤ 2} := by
    refine Submodule.map_le_iff_le_comap.2 (sSup_le ?_)
    rintro _ ⟨S', μ', h1, h2, rfl⟩ z hz
    have hmemS : S' ∈ {S' : Submodule ℂ H | ∃ μ', Formalism.MainNotions.S.IsKTypeOf ε σ μ' S' ∧
        Formalism.REAL.nsq (μ' - μ) ≤ 2} := ⟨μ', h1, h2⟩
    exact le_sSup hmemS hz
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (hMH ⟨_, hTM (apply_mem_nbr haA i j), rfl⟩)
end UpperTheory.Lit.Bur.KShift
