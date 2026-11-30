-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.LemK.exists_highest_weight_lift_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:23:53.105955+00:00
-- url     : https://prove2.me/submissions/926ad78b-e27a-4987-9dc7-eb5929f80194

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_c0.hex_9a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KUnitB
import Definitions.hex_7a.hex_d9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_LayerOrth
import Definitions.hex_18.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_ExistsIrreducibleHighestWeightSubmodule
import Theorems.hex_22.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_k3vdTA_isKUnitary
import Theorems.hex_f7.hex_c9.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_k3vdTA_e
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ae.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_lift_khw
import Theorems.hex_79.hex_16.Thm_ReciprocityTheory_ChartRestriction_DS_starProjection_comm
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
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ D}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
theorem _root_.solution (hU : IsKUnitary ε E) {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {B : Fin n → Fin n → Module.End ℂ Y} (f : (Fin n → D) →ₗ[ℂ] Y) {S : Submodule ℂ (Fin n → D)}
    (hfd : FiniteDimensional ℂ S) (hS : IsKStableSub ε (tensVd E) S)
    (hf : ∀ a b, ε a = ε b → ∀ x ∈ S, f (tensVd E a b x) = B a b (f x)) {x₀ : Fin n → D} (hx₀ : x₀ ∈ S)
    {μ : Fin n → ℝ} (hy : IsKHWVec ε B μ (f x₀)) :
    ∃ x ∈ S, IsKHWVec ε (tensVd E) μ x ∧ f x = f x₀ := by
  classical
  set e := WithLp.linearEquiv 2 ℂ (Fin n → D) with he_def
  set S' : Submodule ℂ (WithLp 2 (Fin n → D)) := S.comap e.toLinearMap with hS'_def
  have hmem : ∀ z, z ∈ S' ↔ e z ∈ S := fun z => Iff.rfl
  have hfd' : FiniteDimensional ℂ S' := by
    have hinj : Function.Injective (e.toLinearMap.domRestrict S') := by
      intro u v huv
      apply Subtype.ext
      exact e.injective (by simpa using huv)
    exact Module.Finite.of_injective
      ((e.toLinearMap.domRestrict S').codRestrict S (fun z => (hmem z).1 z.2)) (by
        intro u v huv; apply hinj; simpa [LinearMap.codRestrict] using congrArg Subtype.val huv)
  haveI : CompleteSpace S' := FiniteDimensional.complete ℂ S'
  have hU' := k3vdTA_isKUnitary (ε := ε) hU
  have hS' : IsKStableSub ε (coordinateTensorEndAction E) S' := by
    intro a b hab z hz
    rw [hmem] at hz ⊢
    rw [he_def, k3vdTA_e, ← he_def]
    exact hS a b hab _ hz
  set P := S'.starProjection with hP
  set f' : WithLp 2 (Fin n → D) →ₗ[ℂ] Y := f ∘ₗ e.toLinearMap ∘ₗ (P : WithLp 2 (Fin n → D) →ₗ[ℂ] _)
  have hPS : ∀ z, e (P z) ∈ S := fun z => (hmem _).1 (S'.starProjection_apply_mem z)
  have hf' : ∀ a b, ε a = ε b → ∀ x, f' (coordinateTensorEndAction E a b x) = B a b (f' x) := by
    intro a b hab x
    have h1 : P (coordinateTensorEndAction E a b x) = coordinateTensorEndAction E a b (P x) := starProjection_comm hU' hS' hab x
    simp only [f', LinearMap.comp_apply, ContinuousLinearMap.coe_coe, h1]
    change f (e (coordinateTensorEndAction E a b (P x))) = B a b (f (e (P x)))
    rw [he_def, k3vdTA_e, ← he_def]
    exact hf a b hab _ (hPS x)
  have hx₀' : e.symm x₀ ∈ S' := by rw [hmem]; simpa using hx₀
  have hPx₀ : P (e.symm x₀) = e.symm x₀ := Submodule.starProjection_eq_self_iff.2 hx₀'
  have hfx₀ : f' (e.symm x₀) = f x₀ := by simp [f', hPx₀]
  obtain ⟨x, hxS, -, hkhw, hfx⟩ := lift_khw hU' f' hf' hfd' hS' hx₀' (μ := μ) (by rwa [hfx₀])
  have hPx : P x = x := Submodule.starProjection_eq_self_iff.2 hxS
  refine ⟨e x, (hmem x).1 hxS, ⟨fun a => ?_, fun a b hab hε => ?_⟩, ?_⟩
  · have := congrArg e (hkhw.1 a)
    rw [he_def, k3vdTA_e, ← he_def, map_smul] at this
    exact this
  · have := congrArg e (hkhw.2 a b hab hε)
    rw [he_def, k3vdTA_e, ← he_def, map_zero] at this
    exact this
  · rw [← hfx₀, ← hfx]; simp [f', hPx]
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK
