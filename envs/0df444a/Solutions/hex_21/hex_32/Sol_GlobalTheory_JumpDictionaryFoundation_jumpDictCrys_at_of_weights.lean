-- Prove2me | solution 1 for GlobalTheory.JumpDictionaryFoundation.jumpDictCrys_at_of_weights
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:07:41.321145+00:00
-- url     : https://prove2.me/submissions/6fcfcaaa-e7d7-4d85-8edf-8e35f9362014

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_00.hex_87.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistedGLEmbedding
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Theorems.hex_8d.hex_0a.Thm_GlobalTheory_JumpDictionaryFoundation_jumpsAre_of_mult
import Theorems.hex_d4.hex_2d.Thm_GlobalTheory_JumpDictionaryFoundation_summand_of_complement
import Theorems.hex_c9.hex_55.Thm_GlobalTheory_JumpDictionaryFoundation_shift_embOver
import Theorems.hex_4a.hex_10.Thm_GlobalTheory_JumpDictionaryFoundation_blockWith
import Theorems.hex_5e.hex_65.Thm_P2M_GlobalTheory_JumpDictionaryFoundation_fullPar_eq__198775157b4a
import Theorems.hex_1d.hex_60.Thm_GlobalTheory_JumpDictionaryFoundation_weightTie_of_weightParam
import Theorems.hex_7b.hex_89.Thm_GlobalTheory_JumpDictionaryFoundation_blockCharParam_of_charTie
import Theorems.hex_40.hex_ed.Thm_GlobalTheory_JumpDictionaryFoundation_exists_family
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_2f.hex_a6.Thm_Reformulated_AutPerF_Bcris_map_congr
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
import Theorems.hex_ca.hex_5f.Thm_Reformulated_AutPerF_Bst_map_congr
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.JumpDictionaryFoundation
variable (D : D7)
namespace GlobalTheory.JumpDictionaryFoundation
theorem _root_.solution (hW : WeightParam D) (hT : GlobalTheory.IndefiniteRowSideFullHecke.TwistedGLEmbedding.CharTie D)
    (hG2 : GlobalTheory.IndefiniteRowSideFullHecke.TwistedGLEmbedding.Weights_at D) (hR : ∀ i, GlobalTheory.IndefiniteRowSideFullHecke.DeterminantInTorus.RxConcl D i)
    (hG : AlgebraicCharacter_at D) (hC : GlobalTheory.TwSys.Cheb) (hZ : GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple.Complement_at D) :
    JumpDictCrys_at D := by
  obtain ⟨hc, ht⟩ := hG2 (weightTie_of_weightParam D hW) hT
  have hd : ∀ i r, GoodR D.nd i r → ∀ w hw, GlobalTheory.IndefiniteRowSideFullHecke.TwistedGLEmbedding.DeRhamAt (D := D) i w hw r := by
    intro i r hr w hw
    by_cases hl : ∃ k, D.nd.l i = D.host.g k
    · exact (ht i hl r hr w hw).1
    · exact (hc i (not_exists.1 hl) r hr w hw).2
  refine ⟨⟨fun i x r hr w hw => ?_, ⟨true, fun _ _ => shift D, fun i x r hr w hw τ ρ b hτ => ?_,
    blockWith D hG hC (blockCharParam_of_charTie D hT)⟩, summand_of_complement D hZ⟩,
    fun i hl x r hr w hw => ?_⟩
  · obtain ⟨r', h', rfl⟩ := exists_family D (hR i) hr
    exact (hd i r' h' w hw).1 x
  · obtain ⟨r', h', rfl⟩ := exists_family D (hR i) hr
    obtain ⟨h1, h2⟩ := hd i r' h' w hw
    have key : GlobalTheory.IndefiniteRowSideFullHecke.TwistedGLEmbedding.HasJumps i w hw (r' x) τ ((PP D i ρ).map fun p =>
        sgnOf true b * p + (shift D (embOver D ρ b) : ℚ)) := by
      rw [shift_embOver]
      cases b
      · have h := (((h2 τ).2 ρ).1 hτ).1 x
        rw [fullPar_eq'] at h
        convert h using 1
        refine Multiset.map_congr rfl fun p _ => ?_
        simp only [sgnOf]
        norm_num
        ring
      · have h := (((h2 τ).2 ρ).2 hτ).1 x
        rw [fullPar_eq'] at h
        convert h using 1
        refine Multiset.map_congr rfl fun p _ => ?_
        simp only [sgnOf]
        norm_num
        ring
    exact jumpsAre_of_mult D i w hw _ hr.1 (h1 x) τ _ key.1 key.2
  · obtain ⟨r', h', rfl⟩ := exists_family D (hR i) hr
    exact (hc i hl r' h' w hw).1 x
end GlobalTheory.JumpDictionaryFoundation
