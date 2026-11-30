-- Prove2me | solution 1 for GlobalTheory.Dec.PsiAn.analyticAt_posPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:50:19.748863+00:00
-- url     : https://prove2.me/submissions/9b49b04c-9d50-4d4d-9bc0-43a77c358c2c

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_eb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiHolomorphicNearPositiveMatricesAtOneStatement
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_06.hex_9b.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IndefiniteUnitaryPreservesForm
import Definitions.hex_64.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic
import Theorems.hex_29.hex_b0.Thm_GlobalTheory_Dec_PsiAn_eq_zero_of_anticomm
import Theorems.hex_44.hex_0f.Thm_GlobalTheory_Dec_PsiAn_continuousAt_posPart
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_61.hex_9c.Thm_GlobalTheory_Dec_posPart_posDef_sq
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
open Matrix Filter Formalism.MainNotions.S Formalism.REAL
open scoped InnerProductSpace ComplexOrder ContDiff Topology Matrix.Norms.L2Operator MatrixOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.PsiAn
variable {n : ℕ}
namespace GlobalTheory.Dec.PsiAn
theorem _root_.solution {g : Matrix (Fin n) (Fin n) ℂ} (hg : IsUnit g) : AnalyticAt ℝ posPart g := by
  obtain ⟨hpd, hsq⟩ := posPart_posDef_sq hg
  set p0 := posPart g with hp0
  let T : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    p0 • ContinuousLinearMap.id ℂ _ + (ContinuousLinearMap.id ℂ _).smulRight p0
  have hT : ∀ x, T x = p0 * x + x * p0 := fun x => rfl
  have hTinj : Function.Injective T := by
    intro x y hxy
    rw [hT, hT] at hxy
    have hz : p0 * (x - y) + (x - y) * p0 = 0 := by
      rw [mul_sub, sub_mul,
        show p0 * x - p0 * y + (x * p0 - y * p0) = (p0 * x + x * p0) - (p0 * y + y * p0) by abel,
        hxy, sub_self]
    exact sub_eq_zero.1 (eq_zero_of_anticomm hpd hz)
  let f' : Matrix (Fin n) (Fin n) ℂ ≃L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (LinearEquiv.ofInjectiveEndo (T : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ)
      hTinj).toContinuousLinearEquiv
  have hf' : HasFDerivAt (fun p : Matrix (Fin n) (Fin n) ℂ => p * p)
      (f' : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Matrix (Fin n) (Fin n) ℂ) p0 := by
    refine ((hasFDerivAt_id (𝕜 := ℂ) p0).mul' (hasFDerivAt_id (𝕜 := ℂ) p0)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun x => ?_
    show p0 * x + x * p0 = T x
    rw [hT]
  have hF : ContDiffAt ℂ ω (fun p : Matrix (Fin n) (Fin n) ℂ => p * p) p0 :=
    contDiffAt_id.mul contDiffAt_id
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hL : AnalyticAt ℂ (hF.localInverse hf' hn) (p0 * p0) :=
    (hF.to_localInverse hf' hn).analyticAt
  have hleft : ∀ᶠ p in 𝓝 p0, hF.localInverse hf' hn (p * p) = p :=
    (hF.hasStrictFDerivAt' hf' hn).eventually_left_inverse
  have hev : posPart =ᶠ[𝓝 g] fun x => hF.localInverse hf' hn (xᴴ * x) := by
    filter_upwards [(continuousAt_posPart hg).eventually hleft, Units.isOpen.mem_nhds hg]
      with x hx hux
    rw [← (posPart_posDef_sq hux).2]
    exact hx.symm
  have hstar : AnalyticAt ℝ (fun x : Matrix (Fin n) (Fin n) ℂ => star x) g :=
    ((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
      Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ).analyticAt g
  have hq : AnalyticAt ℝ (fun x : Matrix (Fin n) (Fin n) ℂ => xᴴ * x) g := by
    have h3 := hstar.mul (analyticAt_id : AnalyticAt ℝ id g)
    have e3 : ((fun x : Matrix (Fin n) (Fin n) ℂ => star x) * id) = fun x => xᴴ * x := by
      funext x
      simp [Matrix.star_eq_conjTranspose]
    rw [e3] at h3
    exact h3
  have hL' : AnalyticAt ℝ (hF.localInverse hf' hn) (gᴴ * g) := by
    rw [← hsq]; exact hL.restrictScalars
  exact (AnalyticAt.comp (f := fun x : Matrix (Fin n) (Fin n) ℂ => xᴴ * x) hL' hq).congr hev.symm
end GlobalTheory.Dec.PsiAn
