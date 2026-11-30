-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.BData.orbitNZ_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:36:16.670443+00:00
-- url     : https://prove2.me/submissions/f8c25b96-d105-4339-b5d3-d4b0d1b2b680

import Definitions.hex_d0.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_BesselExistenceUniformOfFacts
import Definitions.hex_2d.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SmoothVectorsTranslateUnitary
import Theorems.hex_32.hex_12.Thm_Formalism_MainNotions_LeviCoordinates_smooth_vectors_add
import Theorems.hex_9f.hex_2b.Thm_Formalism_MainNotions_LeviCoordinates_smooth_vectors_smul
import Theorems.hex_83.hex_25.Thm_Formalism_MainNotions_LeviCoordinates_BData_orbitSmooth_of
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open scoped InnerProductSpace ENNReal ContDiff
open Formalism.MainNotions.S Formalism.MainNotions.CayleySignature
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.MainNotions.LeviCoordinates.BData
variable (X : BData)
variable {X}
namespace Formalism.MainNotions.LeviCoordinates.BData
theorem _root_.solution (hX : X.Hyp) {B : X.H → X.Vp} (hB : X.IsFun B) (hw : X.LowSmooth) (hc : X.SmoothCyc) :
    X.OrbitNZ B := by
  by_contra hne
  have hz : ∀ g ∈ X.G, B (X.σ g X.w) = 0 := by
    intro g hg
    by_contra h
    exact hne ⟨g, hg, h⟩
  obtain ⟨⟨hadd, hsm, -, -⟩, ⟨C, Ws, hWs, hbd⟩, x, hx, hBx⟩ := hB
  have hos := orbitSmooth_of hX hw
  have hpos : 0 < ‖B x‖ := norm_pos_iff.2 hBx
  have hsum0 : ∀ v : X.H, 0 ≤ (Ws.map fun w => ‖dsigW (k := X.k) (r := X.r) X.σ w v‖).sum := by
    intro v
    refine List.sum_nonneg fun a ha => ?_
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 ha
    exact norm_nonneg _
  have hC : 0 < C := by
    by_contra hC
    have h1 := hbd x hx
    have h2 : C * (Ws.map fun w => ‖dsigW (k := X.k) (r := X.r) X.σ w x‖).sum ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (hsum0 x)
    linarith
  obtain ⟨N, c, g, hg, hlt⟩ := hc x hx Ws (fun w hw' => (hWs w hw').2) (‖B x‖ / C) (div_pos hpos hC)
  have h00 : (0 : X.H) ∈ smoothVecs (k := X.k) (r := X.r) X.σ ∧ B 0 = 0 := by
    have h1 := smooth_vectors_smul (σ := X.σ) 0 hw
    have h2 := hsm 0 X.w hw
    rw [zero_smul] at h1 h2
    rw [zero_smul] at h2
    exact ⟨h1, h2⟩
  have hy : ∀ s : Finset (Fin N), (∑ i ∈ s, c i • X.σ (g i) X.w) ∈ smoothVecs (k := X.k) (r := X.r) X.σ ∧
      B (∑ i ∈ s, c i • X.σ (g i) X.w) = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using h00
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := smooth_vectors_smul (σ := X.σ) (c a) (hos (g a) (hg a))
      refine ⟨smooth_vectors_add h1 ih.1, ?_⟩
      rw [hadd _ h1 _ ih.1, ih.2, hsm _ _ (hos (g a) (hg a)), hz _ (hg a), smul_zero, add_zero]
  obtain ⟨y1, y2⟩ := hy Finset.univ
  set y : X.H := ∑ i, c i • X.σ (g i) X.w with hydef
  have hny := smooth_vectors_smul (σ := X.σ) (-1) y1
  have hxy : x - y = x + (-1 : ℂ) • y := by rw [neg_one_smul, sub_eq_add_neg]
  have hsm' : x - y ∈ smoothVecs (k := X.k) (r := X.r) X.σ := by rw [hxy]; exact smooth_vectors_add hx hny
  have hBxy : B (x - y) = B x := by
    rw [hxy, hadd _ hx _ hny, hsm _ _ y1, y2, smul_zero, add_zero]
  have h3 := hbd (x - y) hsm'
  rw [hBxy] at h3
  have h4 : C * (Ws.map fun w => ‖dsigW (k := X.k) (r := X.r) X.σ w (x - y)‖).sum < C * (‖B x‖ / C) :=
    mul_lt_mul_of_pos_left hlt hC
  rw [mul_div_cancel₀ _ hC.ne'] at h4
  linarith
end Formalism.MainNotions.LeviCoordinates.BData
