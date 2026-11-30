-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:37:13.787128+00:00
-- url     : https://prove2.me/submissions/50cec8a6-5445-4c58-a503-eae181044552

import Definitions.hex_65.hex_3b.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_GeneratorImageIsSymbol
import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Theorems.hex_b2.hex_a7.Thm_Formalism_MainNotions_G_symbolGeneratorData_hom_iff
import Theorems.hex_57.hex_af.Thm_Formalism_MainNotions_G_symbolGeneratorData_IT_hom
import Theorems.hex_57.hex_b1.Thm_Formalism_MainNotions_G_symbolGeneratorData_SyS_comp
import Theorems.hex_1c.hex_95.Thm_Formalism_MainNotions_G_symbolGeneratorData_inWj_compN
import Theorems.hex_d4.hex_bf.Thm_Formalism_MainNotions_G_symbolGeneratorData_fixed_symbol_factor_integral
import Theorems.hex_ef.hex_b1.Thm_Formalism_MainNotions_G_symbolGeneratorData_terms_of_agen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_30.hex_11.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bs_restRawTops
import Theorems.hex_13.hex_6a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_clean_symbol_order
import Theorems.hex_81.hex_52.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_hasMultideg_iff_weighted_homog
import Theorems.hex_86.hex_99.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inA_iff_inWj0
import Theorems.hex_13.hex_0f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_weighted_component
import Theorems.hex_23.hex_04.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_C
import Theorems.hex_eb.hex_94.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_mul
import Theorems.hex_87.hex_57.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_sub
import Theorems.hex_10.hex_a0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_zero
import Theorems.hex_d0.hex_fd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_localiser_vanishing_off_plane
import Theorems.hex_69.hex_93.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_multideg_unique
import Theorems.hex_0e.hex_78.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_order_claim_of_residue_form
import Theorems.hex_37.hex_86.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_raw_term_order_ge_off_plane
import Theorems.hex_0f.hex_39.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_symbol_order_ge_level
import Theorems.hex_bb.hex_dd.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_weighted_component_substitute_comm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_33.hex_5e.Thm_P2M_Formalism_MainNotions_G_WittFrameLocaliserOrders_bc_claim__17130d318a61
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
variable {p n' r K : ℕ} [Fact p.Prime] [NeZero n'] [NeZero r] [NeZero K] {O : Type} [CommRing O] [IsDomain O]
    [IsDiscreteValuationRing O] [Algebra (WF p n') O] (X : Ctx p n' r K O)
local notation "PP" => MvPolynomial (TV n' (r + K)) (KK O)
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution (D : Formalism.BasicNotions.D7) (c' o : ℕ) (T Z Y' : PP) (hZ : Z ∈ X.SyS) (hY : InWj X.S.w Y' 0)
    (hT : T = Z * X.fixedSymbolFactor c' + C (algebraMap O (KK O) ((p : O) ^ c')) * Y')
    (ho : ∀ m ∈ T.support, normDeg r m = o) : Realisable p n' X.S.w n' r X.g c' o T := by
  obtain ⟨W, hW, hWe⟩ := SyS_comp (IT_hom (fixed_symbol_factor_integral X c')) hZ o
  obtain ⟨l, hl, hle⟩ := terms_of_agen X c' o hW
  have hTo := ((hom_iff _ _).1 ho).weightedHomogeneousComponent_same

  have hdiff : InWj X.S.w (C (algebraMap O (KK O) (X.S.w ^ o)) * T - W * X.fixedSymbolFactor c') (o + c') := by
    have e1 : T = weightedHomogeneousComponent (normalVariableWeight n' (r + K) r) o (Z * X.fixedSymbolFactor c') +
        C (algebraMap O (KK O) ((p : O) ^ c')) * weightedHomogeneousComponent (normalVariableWeight n' (r + K) r) o Y' := by
      conv_lhs => rw [← hTo, hT]
      rw [map_add, C_mul', C_mul', map_smul]
    have e2 : C (algebraMap O (KK O) (X.S.w ^ o)) * T - W * X.fixedSymbolFactor c' =
        C (algebraMap O (KK O) (X.S.w ^ (o + c') * X.S.w ^ c')) *
          weightedHomogeneousComponent (normalVariableWeight n' (r + K) r) o Y' := by
      rw [← hWe]
      conv_lhs => rw [e1]
      have hp : (p : O) ^ c' = X.S.w ^ c' * X.S.w ^ c' := by
        rw [← X.hO.1, ← pow_mul, ← pow_add]; congr 1; omega
      rw [hp, pow_add]
      simp only [map_mul, C_mul]
      ring
    rw [e2]
    have := inWj_mul (inWj_C (σ := TV n' (r + K)) (w := X.S.w) (o + c') (X.S.w ^ c')) (inWj_compN (r := r) o hY)
    simpa using this
  obtain ⟨F0, hA, _, hW0, hG⟩ := clean_symbol_order D (symbol_order_ge_level D) (raw_term_order_ge_off_plane D (localiser_vanishing_off_plane D) (bs_restRawTops D))
    (order_claim_of_residue_form D (bc_claim' D)) p n' r (r + K) O X.S X.hO X.hH X.Fr X.L₁ X.N₁ X.hV X.Q X.hT X.g X.hg c' o
    l.length (fun i => l[i.1]) (fun i => hl _ (List.getElem_mem i.2))
  rw [Fin.sum_univ_fun_getElem l (fun τ => τ.sym p n' X.S.w X.Fr X.hH.2.2.1 X.g c' ((2 * X.Q + 3) * c') c'),
    ← hle] at hW0
  have hF0 : InWj X.S.w (subst p n' O X.S.w n' r X.g F0 - C (algebraMap O (KK O) (X.S.w ^ o)) * T) (o + c') := by
    have := inWj_sub hW0 hdiff
    have e : subst p n' O X.S.w n' r X.g F0 - C (algebraMap O (KK O) (X.S.w ^ o)) * T =
        (subst p n' O X.S.w n' r X.g F0 - W * X.fixedSymbolFactor c') -
          (C (algebraMap O (KK O) (X.S.w ^ o)) * T - W * X.fixedSymbolFactor c') := by ring
    rw [e]; exact this
  by_cases h0 : T = 0
  · refine ⟨0, (inA_iff_inWj0 (w := X.S.w) _).2 (inWj_zero 0), fun d' _ => Submodule.zero_mem _, ?_, ?_⟩
    · rw [h0, map_zero, mul_zero, sub_zero]; exact inWj_zero _
    · intro g' _ _
      show InWj X.S.w (subst p n' O X.S.w n' r g' 0) (o + c')
      rw [map_zero]; exact inWj_zero _
  by_cases hd : ∃ d, HasMultideg T d
  · obtain ⟨d, hd⟩ := hd
    refine ⟨weightedHomogeneousComponent (coordinatePositionWeight n' (r + K)) d F0,
      (integral_iff_order_zero X.S.w _).2 (inWPow_weighted_component d ((integral_iff_order_zero X.S.w _).1 hA)), ?_, ?_, ?_⟩
    · intro d' hd'
      rw [multideg_unique h0 hd hd']
      exact (hasMultideg_iff_weighted_homog _ _).2 (weightedHomogeneousComponent_isWeightedHomogeneous _ _)
    · have hs : IsWeightedHomogeneous (coordinatePositionWeight n' (r + K)) (C (algebraMap O (KK O) (X.S.w ^ o)) * T) d :=
        ((hasMultideg_iff_weighted_homog _ _).1 hd).C_mul _
      have := inWPow_weighted_component d hF0
      rw [map_sub, weighted_component_substitute_comm, hs.weightedHomogeneousComponent_same] at this
      exact this
    · intro g' hg' hne
      have := inWPow_weighted_component d (hG g' hg' hne)
      show InWj X.S.w (subst p n' O X.S.w n' r g' _) _
      rw [← weighted_component_substitute_comm]
      exact this
  · exact ⟨F0, hA, fun d h => absurd ⟨d, h⟩ hd, hF0, hG⟩
end Formalism.MainNotions.G.symbolGeneratorData
