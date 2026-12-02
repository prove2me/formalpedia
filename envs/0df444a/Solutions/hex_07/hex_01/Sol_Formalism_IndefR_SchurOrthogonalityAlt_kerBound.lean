-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.kerBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:32:03.625645+00:00
-- url     : https://prove2.me/submissions/dd146d58-1a88-43dc-9952-7f662c9778cc

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport
import Theorems.hex_c6.hex_b0.Thm_Formalism_IndefR_SchurOrthogonalityAlt_expS_continuous
import Theorems.hex_15.hex_1c.Thm_Formalism_IndefR_SchurOrthogonalityAlt_kerDeriv_continuous
import Theorems.hex_3c.hex_c7.Thm_Formalism_IndefR_SchurOrthogonalityAlt_ker_vanish
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_45.hex_6e.Thm_PI_KFinSmoothW_Gard_umat_closedEmb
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution {Φ : Matrix (Fin n) (Fin n) ℂ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    ∃ bnd : UJ ε → ℝ, Continuous bnd ∧ HasCompactSupport bnd ∧ ∀ (h : UJ ε), ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖fderiv ℝ Φ (NormedSpace.exp (t • -Z) * umat h) (NormedSpace.exp (t • -Z) * -Z * umat h)‖ ≤ bnd h := by
  have hum : Continuous (umat : UJ ε → Matrix (Fin n) (Fin n) ℂ) := (Gard.umat_closedEmb ε).continuous
  have hf : Continuous (fun p : UJ ε × ℝ =>
      ‖fderiv ℝ Φ (NormedSpace.exp (p.2 • -Z) * umat p.1) (NormedSpace.exp (p.2 • -Z) * -Z * umat p.1)‖) :=
    (kerDeriv_continuous hΦ Z continuous_snd (hum.comp continuous_fst)).norm
  have hfc : ∀ h : UJ ε, Continuous (fun t : ℝ =>
      ‖fderiv ℝ Φ (NormedSpace.exp (t • -Z) * umat h) (NormedSpace.exp (t • -Z) * -Z * umat h)‖) :=
    fun h => (kerDeriv_continuous hΦ Z continuous_id continuous_const).norm
  have hKc : IsCompact ((fun q : ℝ × Matrix (Fin n) (Fin n) ℂ => NormedSpace.exp (q.1 • Z) * q.2) ''
      (Icc (-1 : ℝ) 1 ×ˢ tsupport Φ)) :=
    (isCompact_Icc.prod hΦc).image (((expS_continuous Z).comp continuous_fst).mul continuous_snd)
  have hvan : ∀ h : UJ ε, umat h ∉ ((fun q : ℝ × Matrix (Fin n) (Fin n) ℂ => NormedSpace.exp (q.1 • Z) * q.2) ''
      (Icc (-1 : ℝ) 1 ×ˢ tsupport Φ)) → ∀ t ∈ Icc (-1 : ℝ) 1,
      ‖fderiv ℝ Φ (NormedSpace.exp (t • -Z) * umat h) (NormedSpace.exp (t • -Z) * -Z * umat h)‖ = 0 := by
    intro h hh t ht
    rw [norm_eq_zero]
    by_contra hne
    apply hh
    refine ⟨(t, NormedSpace.exp (t • -Z) * umat h), ⟨ht, ker_vanish Z (umat h) t hne⟩, ?_⟩
    show NormedSpace.exp (t • Z) * (NormedSpace.exp (t • -Z) * umat h) = umat h
    rw [← Matrix.mul_assoc, expS_mul_neg, Matrix.one_mul]
  refine ⟨fun h => sSup ((fun t : ℝ =>
      ‖fderiv ℝ Φ (NormedSpace.exp (t • -Z) * umat h) (NormedSpace.exp (t • -Z) * -Z * umat h)‖) ''
        Icc (-1 : ℝ) 1), isCompact_Icc.continuous_sSup hf, ?_, ?_⟩
  · refine HasCompactSupport.intro ((Gard.umat_closedEmb ε).isCompact_preimage hKc) ?_
    intro h hh
    have him : (fun t : ℝ =>
        ‖fderiv ℝ Φ (NormedSpace.exp (t • -Z) * umat h) (NormedSpace.exp (t • -Z) * -Z * umat h)‖) ''
          Icc (-1 : ℝ) 1 = {0} := by
      apply Set.eq_singleton_iff_unique_mem.2
      refine ⟨⟨0, ⟨by norm_num, by norm_num⟩, hvan h hh 0 ⟨by norm_num, by norm_num⟩⟩, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      exact hvan h hh t ht
    simp only [him, csSup_singleton]
  · intro h t ht
    exact le_csSup (isCompact_Icc.image (hfc h)).bddAbove (mem_image_of_mem _ ht)
end Formalism.IndefR.SchurOrthogonalityAlt
