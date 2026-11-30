-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpTrans.amplitude_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:29:56.746192+00:00
-- url     : https://prove2.me/submissions/9c08f359-0473-425f-9ab6-ce542b2b9ce6

import Definitions.hex_62.hex_85.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpRootCut
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_1e.hex_b1.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpTrans
import Theorems.hex_77.hex_06.Thm_Formalism_MainNotions_S_Pv_AmpTrans_quot_meas_not_mem_UH_eq_zero
import Theorems.hex_91.hex_4a.Thm_Formalism_MainNotions_S_Pv_AmpTrans_quot_transport
import Theorems.hex_c4.hex_da.Thm_Formalism_MainNotions_S_Pv_AmpTrans_norm_psi
import Theorems.hex_42.hex_23.Thm_Formalism_MainNotions_S_Pv_AmpTrans_smulRight_smul_smul
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_37.hex_27.Thm_Formalism_MainNotions_BesselShellMomentBounds_hsNormSq_smul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3a.hex_6d.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_rp_repOfHC
import Theorems.hex_b1.hex_dd.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_urep_of_DS
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open MeasureTheory Matrix
open scoped ENNReal InnerProductSpace
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpTrans
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpTrans
theorem _root_.solution : Formalism.MainNotions.S.Pv.LemmaJ.AmpTransport := by
  intro D τ w w' θ W hW lam' A hA hT hT' n n' g₀ hn hn' hg₀ θ' hθ' μ₀ νR hμ₀ hq
  have hG : IsHaarOn (UH (Hpk D.R.k D.R.rS)) W.μG := hW.2.2.2.2.2.2.1
  refine ⟨quot_transport hG hn'.1 θ' hq, ?_⟩
  have hH : Hpk D.R.k D.R.rS * Hpk D.R.k D.R.rS = 1 := (hpkFacts D.R.k D.R.rS).2.1
  have hHdet : IsUnit (Hpk D.R.k D.R.rS).det := Matrix.isUnit_det_of_left_inverse hH
  have hUH := uHGroup _ (Hpk D.R.k D.R.rS) hHdet
  have hn'U : n' ∈ UH (Hpk D.R.k D.R.rS) := hn'.1
  have hnU : n ∈ UH (Hpk D.R.k D.R.rS) := hn.1
  have ha : IsUnit n'.det := (hUH.2.2 n' hn'U).1
  have hn'inv : n'⁻¹ ∈ UH (Hpk D.R.k D.R.rS) := (hUH.2.2 n' hn'U).2
  set μS := ENNReal.ofReal θ' • μ₀.map (fun x => fun i j => (n'⁻¹ * Matrix.of x * n') i j) with hμS
  have hS0 : μS ≠ 0 := by
    intro h0
    have h1 := hq (fun _ => 1) measurable_const
    rw [h0] at h1
    simp at h1
    exact hG.2.1 h1
  have hSc : μS {x | Matrix.of x ∉ UH (Hpk D.R.k D.R.rS)} = 0 := by
    rw [hμS, Measure.smul_apply, smul_eq_mul,
      show (fun x : Mt D.R.k D.R.rS => fun i j => (n'⁻¹ * Matrix.of x * n') i j) = ⇑(conjE n' ha) from rfl,
      MeasurableEquiv.map_apply]
    refine mul_eq_zero_of_right _ (measure_mono_null ?_ hμ₀)
    intro x hx hR
    apply hx
    have hxU : Matrix.of x ∈ UH (Hpk D.R.k D.R.rS) := hR.1.1
    show n'⁻¹ * Matrix.of x * n' ∈ UH (Hpk D.R.k D.R.rS)
    exact hUH.2.1 _ (hUH.2.1 _ hn'inv _ hxU) _ hn'U
  have hνUH : ∀ᵐ x ∂νR, Matrix.of x ∈ UH (Hpk D.R.k D.R.rS) :=
    ae_iff.2 (quot_meas_not_mem_UH_eq_zero hG hS0 hSc hq)
  have hσ := Formalism.MainNotions.LowestKTypeMultiplicity.urep_of_DS hA.2.1
  have hv0 := hA.2.2.2.2.1
  have hπ1 : W.π 1 = 1 := (Formalism.MainNotions.LowestKTypeMultiplicity.rp_repOfHC _ _ _ _ _ _ hW.2.2.1
    (by rw [hW.2.2.2.2.1]; exact hT) hW.1).1.1
  have hπ'1 : W.π' 1 = 1 := (Formalism.MainNotions.LowestKTypeMultiplicity.rp_repOfHC _ _ _ _ _ _ hW.2.2.2.1
    (by rw [hW.2.2.2.2.2.1]; exact hT') hW.2.1).1.1
  have h1W : ∀ z : Fin (2 * D.R.rS + D.R.k + 1) → ℂ,
      (1 : Matrix (Fin (2 * D.R.rS + D.R.k + 1)) (Fin (2 * D.R.rS + D.R.k + 1)) ℂ) ∈
        UWset D.R.k D.R.rS z := by
    intro z
    exact ⟨hUH.1, fun a => ⟨Matrix.one_mulVec _, Matrix.one_mulVec _⟩, Matrix.one_mulVec _⟩
  have hΦ : ∀ g ∈ UH (Hpk D.R.k D.R.rS), A.Φ (n * g) = psiS D W.z n • A.Φ g := by
    intro g hg
    have h2 := hA.2.2.1.2.2.1 1 (h1W W.z) n hn (A.σ g A.v0)
      (Formalism.MainNotions.LowestKTypeMultiplicity.smooth_orbit hσ hv0 hg)
    rw [one_mul, hπ1, ContinuousLinearMap.one_apply] at h2
    simp only [LocS.Φ]
    rw [hσ.1.2 n hnU g hg, ContinuousLinearMap.comp_apply]
    exact h2
  have hΦ' : ∀ g ∈ UH (Hpk D.R.k D.R.rS), A.Φ' (n' * g) = psiS D W.z' n' • A.Φ' g := by
    intro g hg
    have h2 := hA.2.2.2.1.2.2.1 1 (h1W W.z') n' hn' (A.σ g A.v0)
      (Formalism.MainNotions.LowestKTypeMultiplicity.smooth_orbit hσ hv0 hg)
    rw [one_mul, hπ'1, ContinuousLinearMap.one_apply] at h2
    simp only [LocS.Φ']
    rw [hσ.1.2 n' hn'U g hg, ContinuousLinearMap.comp_apply]
    exact h2
  set K : W.Wq →L[ℂ] W.Wp := ((A.cN : ℂ))⁻¹ • ∫ x, (innerSL ℂ (A.Φ' (Matrix.of x))).smulRight
    (A.Φ (g₀ * (n' * Matrix.of x))) ∂νR with hKdef
  have hL : A.J νR (n * g₀ * n') = psiS D W.z n • K := by
    simp only [LocS.J, ampJ, hKdef]
    rw [smul_comm (psiS D W.z n), ← integral_smul (psiS D W.z n)]
    congr 1
    refine integral_congr_ae (hνUH.mono fun x hx => ?_)
    simp only
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hΦ _ (hUH.2.1 _ hg₀ _ (hUH.2.1 _ hn'U _ hx))]
    have h := smulRight_smul_smul (1 : ℂ) (psiS D W.z n) (A.Φ' (Matrix.of x))
      (A.Φ (g₀ * (n' * Matrix.of x)))
    rw [one_smul, star_one, one_mul] at h
    exact h
  have hR : A.J (ENNReal.ofReal θ' • νR.map (fun x => fun i j => (n' * Matrix.of x) i j)) g₀ =
      ((θ' : ℂ) * star (psiS D W.z' n')) • K := by
    simp only [LocS.J, ampJ, hKdef]
    rw [integral_smul_measure,
      show (fun x : Mt D.R.k D.R.rS => fun i j => (n' * Matrix.of x) i j) = ⇑(lmulE n' ha) from rfl,
      integral_map_equiv, ENNReal.toReal_ofReal hθ'.le]
    have hI : ∫ x, (innerSL ℂ (A.Φ' (Matrix.of (lmulE n' ha x)))).smulRight
        (A.Φ (g₀ * Matrix.of (lmulE n' ha x))) ∂νR =
        star (psiS D W.z' n') • ∫ x, (innerSL ℂ (A.Φ' (Matrix.of x))).smulRight
          (A.Φ (g₀ * (n' * Matrix.of x))) ∂νR := by
      rw [← integral_smul (star (psiS D W.z' n'))]
      refine integral_congr_ae (hνUH.mono fun x hx => ?_)
      show (innerSL ℂ (A.Φ' (n' * Matrix.of x))).smulRight (A.Φ (g₀ * (n' * Matrix.of x))) = _
      rw [hΦ' _ hx]
      have h := smulRight_smul_smul (psiS D W.z' n') (1 : ℂ) (A.Φ' (Matrix.of x))
        (A.Φ (g₀ * (n' * Matrix.of x)))
      rw [one_smul, mul_one] at h
      exact h
    rw [hI, ← Complex.coe_smul]
    simp only [smul_smul]
    congr 1
    ring
  rw [hL, hR, Formalism.MainNotions.BesselShellMomentBounds.hsNormSq_smul (psiS D W.z n) K,
    Formalism.MainNotions.BesselShellMomentBounds.hsNormSq_smul ((θ' : ℂ) * star (psiS D W.z' n')) K]
  have hψ : ‖psiS D W.z n‖ = 1 := by
    unfold psiS
    exact norm_psi _ _ _
  have hψ' : ‖(θ' : ℂ) * star (psiS D W.z' n')‖ = θ' := by
    have h1 : ‖psiS D W.z' n'‖ = 1 := by
      unfold psiS
      exact norm_psi _ _ _
    rw [norm_mul, norm_star, h1, mul_one, Complex.norm_real, Real.norm_of_nonneg hθ'.le]
  rw [hψ, hψ', ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [one_pow, one_mul, _root_.zpow_neg, zpow_ofNat, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]
end Formalism.MainNotions.S.Pv.AmpTrans
