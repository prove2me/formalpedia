-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.decay_of_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:22:30.762592+00:00
-- url     : https://prove2.me/submissions/2296a076-2cd2-4965-887e-8f58370deb8f

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Theorems.hex_3b.hex_2f.Thm_Formalism_MainNotions_BridgeLemma_exists_highest_weight_unit
import Theorems.hex_16.hex_fb.Thm_Formalism_MainNotions_BridgeLemma_hermitian_of_mem_p
import Theorems.hex_3f.hex_3e.Thm_Formalism_MainNotions_BridgeLemma_lowest_K_type_stable
import Theorems.hex_d1.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_orth_proj_commute_compact
import Theorems.hex_85.hex_40.Thm_Formalism_MainNotions_BridgeLemma_projected_exp_estimate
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) : IntegralityFromMetric D := by
  intro hF
  unfold DiscreteSeriesLowestKTypeFormula at hF
  unfold DiscreteSeriesDecayBound
  intro n ε lam hlam H _ _ _ σ hσ E hE h hgap hth k X hk hX
  obtain ⟨w, hw⟩ := exists_highest_weight_unit ε lam σ hσ
  have hrep : IsURepOn (UJset ε) σ := hσ.2.2.1
  have h0P : Formalism.REAL.inP ε (0 : Matrix (Fin n) (Fin n) ℂ) := ⟨by simp [Formalism.REAL.inG], by simp⟩
  have hcore := projected_exp_estimate ε lam hlam σ hrep E _ hE w _ h hgap X hX
    (hF n ε lam hlam H σ hσ E hE w hw h hgap hth X hX).1
    (hF n ε lam hlam H σ hσ E hE w hw h hgap hth 0 h0P).1
  have hJJ : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := by
    unfold Formalism.REAL.Jm
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext a
    split_ifs <;> norm_num
  have hXh : X.conjTranspose = X := (hermitian_of_mem_p ε X hX).1
  have hJinv : (Formalism.REAL.Jm ε)⁻¹ = Formalism.REAL.Jm ε := Matrix.inv_eq_left_inv hJJ
  have hconjX : Formalism.REAL.Jm ε * X * (Formalism.REAL.Jm ε)⁻¹ = -X := by
    rw [hJinv, Matrix.mul_assoc, hX.2, Matrix.mul_neg, ← Matrix.mul_assoc, hJJ, Matrix.one_mul]
  have hJexp : Formalism.REAL.Jm ε * NormedSpace.exp X = NormedSpace.exp (-X) * Formalism.REAL.Jm ε := by
    have hU : IsUnit (Formalism.REAL.Jm ε) := ⟨⟨Formalism.REAL.Jm ε, Formalism.REAL.Jm ε, hJJ, hJJ⟩, rfl⟩
    rw [← hconjX, Matrix.exp_conj _ _ hU, hJinv]
    simp only [Matrix.mul_assoc, hJJ, Matrix.mul_one]
  have hinvexp : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl X)), add_neg_cancel,
      NormedSpace.exp_zero]
  have hexpU : NormedSpace.exp X ∈ UJset ε := by
    show Formalism.REAL.inUJ ε (NormedSpace.exp X)
    unfold Formalism.REAL.inUJ
    rw [← Matrix.exp_conjTranspose, hXh, Matrix.mul_assoc, hJexp, ← Matrix.mul_assoc, hinvexp,
      Matrix.one_mul]
  have hkU : k ∈ UJset ε := by
    obtain ⟨hu, hc⟩ := hk
    have hu1 : k.conjTranspose * k = 1 := Matrix.mem_unitaryGroup_iff'.mp hu
    show Formalism.REAL.inUJ ε k
    unfold Formalism.REAL.inUJ
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, hu1, Matrix.one_mul]
  have hsplit : σ (k * NormedSpace.exp X) = (σ k).comp (σ (NormedSpace.exp X)) :=
    hrep.1.2 k hkU _ hexpU
  have hcomm := orth_proj_commute_compact ε σ hrep hE (lowest_K_type_stable ε lam σ) k hk
  have hnk : ‖σ k‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => by simp [hrep.2.1 k hkU v])
  have heq : E.comp ((σ (k * NormedSpace.exp X)).comp E) =
      (σ k).comp (E ∘L σ (NormedSpace.exp X) ∘L E) := by
    rw [hsplit]
    ext v
    have hc := congrArg (fun F : H →L[ℂ] H => F (σ (NormedSpace.exp X) (E v))) hcomm
    simpa using hc
  rw [heq]
  calc ‖(σ k).comp (E ∘L σ (NormedSpace.exp X) ∘L E)‖
      ≤ ‖σ k‖ * ‖E ∘L σ (NormedSpace.exp X) ∘L E‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ‖E ∘L σ (NormedSpace.exp X) ∘L E‖ := by gcongr
    _ = ‖E ∘L σ (NormedSpace.exp X) ∘L E‖ := one_mul _
    _ ≤ _ := hcore
end Formalism.MainNotions.BridgeLemma
