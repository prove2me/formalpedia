-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.bessel_map_transport_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:37:50.451452+00:00
-- url     : https://prove2.me/submissions/497214a8-4162-46c0-86e0-725b3e8e7cec

import Definitions.hex_de.hex_94.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_ExistsTowerOfLocalSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_51.hex_06.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_OrderedAtRanksOfPositionChange
import Theorems.hex_48.hex_ea.Thm_Formalism_MainNotions_LeviCoordinates_mat_mul_mem_UH_Hpk
import Theorems.hex_d3.hex_44.Thm_Formalism_MainNotions_LeviCoordinates_intertwiner_symm_apply
import Theorems.hex_d7.hex_a1.Thm_Formalism_MainNotions_LeviCoordinates_smooth_vectors_intertwiner_symm
import Theorems.hex_b0.hex_ea.Thm_Formalism_MainNotions_LeviCoordinates_derivative_word_intertwiner_symm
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature Formalism.BasicNotions
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H']
  [InnerProductSpace ℂ H']
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (σ : CayleySignature.Mat k r → (H →L[ℂ] H)) (σ' : CayleySignature.Mat k r → (H' →L[ℂ] H')) (U : H ≃ₗᵢ[ℂ] H')
    (hU : ∀ g ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r), ∀ x, U (σ g x) = σ' g (U x))
    {Vp : Type} [NormedAddCommGroup Vp] [NormedSpace ℂ Vp] (z : Fin (2 * r + k + 1) → ℂ) (ψ : CayleySignature.Mat k r → ℂ)
    (π : CayleySignature.Mat k r → (Vp →L[ℂ] Vp)) (B : H → Vp) (N : ℕ)
    (hB : IsBesselMapSm z ψ σ π B) (hO : HasOrdLe k r N σ B) (hne : ∃ x ∈ smoothVecs (k := k) (r := r) σ, B x ≠ 0) :
    IsBesselMapSm z ψ σ' π (fun x' => B (U.symm x')) ∧ HasOrdLe k r N σ' (fun x' => B (U.symm x')) ∧
      ∃ x' ∈ smoothVecs (k := k) (r := r) σ', B (U.symm x') ≠ 0 := by
  have hs := fun {x' : H'} (hx : x' ∈ smoothVecs (k := k) (r := r) σ') => smooth_vectors_intertwiner_symm σ σ' U hU hx
  obtain ⟨b1, b2, b3, C, Ws, hWs, hbd⟩ := hB
  have hsum : ∀ (Ws : List (List (CayleySignature.Mat k r))), (∀ w ∈ Ws, ∀ X ∈ w, InLieHpk k r X) → ∀ v' : H',
      (Ws.map fun w => ‖dsigW (k := k) (r := r) σ w (U.symm v')‖) =
        (Ws.map fun w => ‖dsigW (k := k) (r := r) σ' w v'‖) := by
    intro Ws hWs v'
    refine List.map_congr_left fun w hw => ?_
    rw [derivative_word_intertwiner_symm σ σ' U hU w (hWs w hw), U.symm.norm_map]
  refine ⟨⟨fun v hv w hw => ?_, fun c v hv => ?_, fun h hh m hm v hv => ?_, C, Ws, hWs, fun v hv => ?_⟩, ?_, ?_⟩
  · show B (U.symm (v + w)) = _
    rw [map_add]; exact b1 _ (hs hv) _ (hs hw)
  · show B (U.symm (c • v)) = _
    rw [map_smul]; exact b2 c _ (hs hv)
  · show B (U.symm (σ' (h * m) v)) = _
    rw [← intertwiner_symm_apply σ σ' U hU _ (mat_mul_mem_UH_Hpk hh.1 hm.1)]
    exact b3 h hh m hm _ (hs hv)
  · rw [← hsum Ws hWs v]; exact hbd _ (hs hv)
  · obtain ⟨C', Ws', hW', hbd'⟩ := hO
    refine ⟨C', Ws', hW', fun v hv => ?_⟩
    rw [← hsum Ws' (fun w hw => (hW' w hw).2) v]; exact hbd' _ (hs hv)
  · obtain ⟨x, hx, hxne⟩ := hne
    refine ⟨U x, ?_, by rwa [U.symm_apply_apply]⟩
    have := smooth_vectors_intertwiner_symm σ' σ U.symm (fun g hg x' => (intertwiner_symm_apply σ σ' U hU g hg x').symm) hx
    simpa using this
end Formalism.MainNotions.LeviCoordinates
