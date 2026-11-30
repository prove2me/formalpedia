-- Prove2me | solution 1 for PositivityTheory.RgBcC.VC.vcKer_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:25:10.389849+00:00
-- url     : https://prove2.me/submissions/af310d15-d62d-4f0c-95e4-a7bdb1c6417b

import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_19.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_UnitaryMemGLs
import Theorems.hex_2d.hex_3c.Thm_PositivityTheory_RgBcC_VC_mem_GLs
import Theorems.hex_60.hex_82.Thm_PositivityTheory_RgBcC_VC_unitary_mem_GLs
import Theorems.hex_76.hex_89.Thm_PositivityTheory_RgBcC_VC_trT_apply
import Theorems.hex_81.hex_8b.Thm_PositivityTheory_RgBcC_VC_one_mem_GLs
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.VC
theorem _root_.solution (hKC : KerComm) (hKN : KerNId) (hNA : NAvg) (hTZ : TrZero) (hLg : LgCpt) : VCKer := by
  intro hWE hWS hGC hGF hFF hNU hKZ hIS n lam E Fr ε ι S Γ T h _ _ μ _ w g τ k hg hk d W₁ W₂ hW hW1 hd1 hd2 N hN ν _
  obtain ⟨H, hHs, hHh, hHtr, hHk, hHq, hHd⟩ := hFF n W₁ W₂ hW hW1
  let A : Mat n → (E.V →L[ℂ] E.V) := fun x => ε (H x)
  have hA : IsField E A := by
    refine ⟨(LinearMap.toContinuousLinearMap ε).contDiff.comp_contDiffOn hHs, fun x hx k₀ => ?_⟩
    have e1 := h.frε k₀.1 (unitary_mem_GLs k₀) (H x) (hHh x hx)
    rw [h.onK k₀] at e1
    have e2 : E.ρ k₀⁻¹ * E.ρ k₀ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    show ε (H (x * k₀.1)) = E.ρ k₀⁻¹ * ε (H x) * E.ρ k₀
    rw [hHk x hx k₀]
    calc ε (k₀.1ᴴ * H x * k₀.1) = (E.ρ k₀⁻¹ * E.ρ k₀) * ε (k₀.1ᴴ * H x * k₀.1) := by rw [e2, one_mul]
      _ = E.ρ k₀⁻¹ * (E.ρ k₀ * ε (k₀.1ᴴ * H x * k₀.1)) := mul_assoc _ _ _
      _ = E.ρ k₀⁻¹ * (ε (H x) * E.ρ k₀) := by rw [← e1]
      _ = E.ρ k₀⁻¹ * ε (H x) * E.ρ k₀ := (mul_assoc _ _ _).symm
  have hAq : QInv W₁ W₂ A := fun q hq h1 h2 x hx => by
    show ε (H (q * x)) = ε (H x)
    rw [hHq q hq h1 h2 x hx]
  have hcomm := hKC hWE hWS hGC hGF hIS n μ E w g τ k hg hk W₁ W₂ hW A hA hAq
  obtain ⟨hks, ⟨R, hR⟩, hbi, -⟩ := hk
  have hid := hKN hNU hKZ hNA n μ E k hks ⟨R, hR⟩ hbi W₁ W₂ hW N hN ν A hA hAq hcomm d.val (mem_GLs d)
  have hd : A d.val = -A 1 := by
    show ε (H d.val) = -ε (H 1)
    rw [hHd d.val (mem_GLs d) hd1 hd2, map_neg]
  rw [hd] at hid
  set B := ∫ u : N, k ((u : G n).val * d.val) ∂ν with hBdef
  have hanti : A 1 * B = -(B * A 1) := by rw [← hid, mul_neg]
  have htr : trT T B = 0 := by
    rw [trT_apply]
    exact hTZ E.V B T (ε (H 1)) (ι (H 1)) ((H 1 * H 1).trace) hHtr
      (h.car _ _ (hHh 1 one_mem_GLs) (hHh 1 one_mem_GLs)) hanti (h.Tε _)
  have hcont : Continuous fun u : N => k ((u : G n).val * d.val) := by
    refine hks.continuousOn.comp_continuous ?_ fun u => ?_
    · exact (Units.continuous_val.comp continuous_subtype_val).matrix_mul continuous_const
    · exact mem_GLs ((u : G n) * d)
  have hNc : IsClosed (N : Set (G n)) := (hNU n W₁ W₂ hW N hN).1
  have hK : IsCompact ((fun u : N => (u : G n)) ⁻¹' ((fun y : G n => y * d) ⁻¹' {y : G n | lg y.val ≤ R})) := by
    refine hNc.isClosedEmbedding_subtypeVal.isCompact_preimage ?_
    have : (fun y : G n => y * d) ⁻¹' {y : G n | lg y.val ≤ R} = (fun y : G n => y * d⁻¹) '' {y : G n | lg y.val ≤ R} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hy
        exact ⟨y * d, hy, by rw [mul_assoc, mul_inv_cancel, mul_one]⟩
      · rintro ⟨z, hz, rfl⟩
        rwa [Set.mem_ofPred_eq, mul_assoc, inv_mul_cancel, mul_one]
    rw [this]
    exact (hLg n R).image (continuous_id.mul continuous_const)
  have hcpt : HasCompactSupport fun u : N => k ((u : G n).val * d.val) := by
    refine HasCompactSupport.intro hK fun u hu => ?_
    refine hR _ (mem_GLs ((u : G n) * d)) ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_le] at hu
    exact hu
  have hint : Integrable (fun u : N => k ((u : G n).val * d.val)) ν := hcont.integrable_of_hasCompactSupport hcpt
  have hphi : (fun u : N => phiOf E T k (u * d)) = fun u : N => trT T (k ((u : G n).val * d.val)) := rfl
  refine ⟨by rw [hphi]; exact (trT T).integrable_comp hint, ?_⟩
  rw [hphi, (trT T).integral_comp_comm hint]
  exact htr
end PositivityTheory.RgBcC.VC
