-- Prove2me | solution 1 for GlobalTheory.Mem.DivModel.exists_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T02:58:02.884083+00:00
-- url     : https://prove2.me/submissions/03c4402e-ad96-4ec0-8cb7-457859002284

import Mathlib
import Definitions.hex_0b.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NuInRange
import Definitions.hex_8c.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsDivStage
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
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.DivModel
open Formalism.BasicNotions NumberField IsDedekindDomain TensorProduct
variable {K : Type} [Field K] [NumberField K] [StarRing K] {V : Type} [AddCommGroup V] [Module K V]
namespace GlobalTheory.Mem.DivModel
theorem _root_.solution {n : ℕ} (v : InfinitePlace K) (b : Module.Basis (Fin n) K V) {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (e : V →ₛₗ[v.embedding] E)
    (h : LinearIndependent ℂ (fun a => e (b a))) :
    ∃ X : Matrix (Fin n) (Fin n) ℂ, IsUnit X.det ∧
      ∀ x, Formalism.HermitianLatticesTheory.cnorm (Matrix.mulVec X⁻¹ (Formalism.HermitianLatticesTheory.vecAt b v x)) = ‖e x‖ := by
  let L : (Fin n → ℂ) →ₗ[ℂ] E := Fintype.linearCombination ℂ (fun a => e (b a))
  have hL : Function.Injective L := h.fintypeLinearCombination_injective
  have hr : Module.finrank ℂ (LinearMap.range L) = n := by
    rw [LinearMap.finrank_range_of_inj hL]; simp
  let c : OrthonormalBasis (Fin n) ℂ (LinearMap.range L) :=
    (stdOrthonormalBasis ℂ (LinearMap.range L)).reindex (finCongr hr)
  let T : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    ((LinearEquiv.ofInjective L hL).trans c.repr.toLinearEquiv).trans (WithLp.linearEquiv 2 ℂ (Fin n → ℂ))
  have hT : IsUnit (LinearMap.toMatrix' T.toLinearMap).det := by
    rw [LinearMap.det_toMatrix']; exact T.isUnit_det'
  refine ⟨(LinearMap.toMatrix' T.toLinearMap)⁻¹, Matrix.isUnit_nonsing_inv_det _ hT, fun x => ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv _ hT, LinearMap.toMatrix'_mulVec]
  have h1 : e x = L (Formalism.HermitianLatticesTheory.vecAt b v x) := by
    conv_lhs => rw [← b.sum_repr x, map_sum]
    simp only [L, Fintype.linearCombination_apply, LinearMap.map_smulₛₗ, Formalism.HermitianLatticesTheory.vecAt]
  have h2 : ‖L (Formalism.HermitianLatticesTheory.vecAt b v x)‖ = ‖c.repr (LinearEquiv.ofInjective L hL (Formalism.HermitianLatticesTheory.vecAt b v x))‖ := by
    rw [LinearIsometryEquiv.norm_map]; rfl
  rw [h1, h2, EuclideanSpace.norm_eq]
  rfl
end GlobalTheory.Mem.DivModel
