-- Prove2me | solution 1 for GlobalTheory.SUVol.exists_traceDensity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:17:48.851352+00:00
-- url     : https://prove2.me/submissions/11f5ac2f-3753-4b9d-b4e7-70a3497998f3

import Mathlib
import Definitions.hex_da.hex_f8.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsCompactDualHaar_372789bc53a272b8
import Definitions.hex_1a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyCompactDualHaar
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDensityOfImmersion
import Theorems.hex_08.hex_9a.Thm_GlobalTheory_SUVol_exists_density_of_immersion
import Theorems.hex_85.hex_68.Thm_GlobalTheory_SUVol_suMat_injective
import Theorems.hex_cb.hex_fc.Thm_GlobalTheory_SUVol_continuous_suMat
import Theorems.hex_c0.hex_88.Thm_GlobalTheory_SUVol_continuous_suExp
import Theorems.hex_b3.hex_48.Thm_GlobalTheory_SUVol_image_suExp_mem_nhds
import Theorems.hex_92.hex_2c.Thm_GlobalTheory_SUVol_det_gram_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_CompactDualExists_exp_strict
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
open GlobalTheory GlobalTheory.SUVol
open MeasureTheory Filter Topology Matrix Metric Set
open scoped ENNReal NNReal
variable {ι : Type} {r : ℕ} {H : ι → Matrix (Fin r) (Fin r) ℂ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.SUVol
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (r : ℕ) (H : ι → Matrix (Fin r) (Fin r) ℂ),
    (∀ i, (H i).IsHermitian ∧ (H i).det ≠ 0) → ∀ [MeasurableSpace (suGrp H)] [BorelSpace (suGrp H)]
    (m : Measure (suGrp H)), m.IsHaarMeasure → ∃ c : ENNReal, c ≠ 0 ∧ c ≠ ⊤ ∧ TraceDensity H m c := by
  intro ι _ r H hH _ _ m hm
  have hd : ∀ i, (H i).det ≠ 0 := fun i => (hH i).2
  let b := Module.finBasis ℝ (suLie H)
  let j : (Fin (Module.finrank ℝ (suLie H)) → ℝ) →L[ℝ] (ι → Matrix (Fin r) (Fin r) ℂ) :=
    LinearMap.toContinuousLinearMap ((suLie H).subtype ∘ₗ b.equivFun.symm.toLinearMap)
  have hb : Continuous b.equivFun.symm := b.equivFun.symm.toLinearMap.continuous_of_finiteDimensional
  have hb' : Continuous b.equivFun := b.equivFun.toLinearMap.continuous_of_finiteDimensional
  let L₀ : (ι → Matrix (Fin r) (Fin r) ℂ) →ₗ[ℝ]
      ((ι → Matrix (Fin r) (Fin r) ℂ) →L[ℝ] (ι → Matrix (Fin r) (Fin r) ℂ)) :=
    LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ LinearMap.mul ℝ _
  have hL₀ : Continuous L₀ := L₀.continuous_of_finiteDimensional
  obtain ⟨c, hc0, hct, hc⟩ := exists_density_of_immersion _ (ι → Matrix (Fin r) (Fin r) ℂ) (suGrp H)
    volume m (fun t => suExp hd (b.equivFun.symm t)) suMat j
    (Subtype.val_injective.comp b.equivFun.symm.injective) (fun g => L₀ (suMat g))
    ((continuous_suExp hd).comp hb)
    (suMat_injective (funext fun i => by
      rw [map_zero]; exact NormedSpace.exp_zero (𝔸 := Matrix (Fin r) (Fin r) ℂ)))
    (by
      refine hasStrictFDerivAt_pi''  fun i => ?_
      have h1 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => Matrix (Fin r) (Fin r) ℂ) i).comp
        j).hasStrictFDerivAt (x := 0)
      have h2 : HasStrictFDerivAt (𝕜 := ℝ) (NormedSpace.exp : Matrix (Fin r) (Fin r) ℂ → _)
          (ContinuousLinearMap.id ℝ _) (((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : ι => Matrix (Fin r) (Fin r) ℂ) i).comp j) 0) := by
        rw [map_zero]; exact GlobalTheory.CompactDualExists.exp_strict
      exact h2.comp 0 h1)
    (hL₀.comp continuous_suMat).continuousAt
    (by ext1 A; exact one_mul A) (fun g h => rfl)
    (fun ε hε => by
      rw [← Set.image_image (suExp hd), LinearEquiv.image_symm_eq_preimage]
      exact image_suExp_mem_nhds hd ((isOpen_ball.preimage hb').mem_nhds (by simpa using hε)))
  set s := ENNReal.ofReal √|(Matrix.of fun k l => trForm (b k).1 (b l).1).det| with hs
  have hs0 : s ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.sqrt_pos.2 (abs_pos.2 (det_gram_ne_zero hH b)))).ne'
  have hst : s ≠ ⊤ := ENNReal.ofReal_ne_top
  refine ⟨c / s, ENNReal.div_ne_zero.2 ⟨hc0, hst⟩, ENNReal.div_ne_top hct hs0, _, b, ?_⟩
  rw [← hs, ENNReal.div_mul_cancel hs0 hst]
  refine hc.congr fun ε => ?_
  congr 2
  ext g
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, fun i => rfl⟩
  · rintro ⟨t, ht, h⟩; exact ⟨t, ht, suMat_injective (funext fun i => (h i).symm)⟩
end GlobalTheory.SUVol
