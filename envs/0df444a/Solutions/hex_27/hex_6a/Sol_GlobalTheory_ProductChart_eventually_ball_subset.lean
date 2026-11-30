-- Prove2me | solution 1 for GlobalTheory.ProductChart.eventually_ball_subset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:15:38.46913+00:00
-- url     : https://prove2.me/submissions/0b9a665a-ac99-407d-b8f9-a8d1eb718014

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormExpSubOneLeExpNorm
import Definitions.hex_b8.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrderedProductExpExpandingRealSmul
import Definitions.hex_17.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyBallSubset
import Theorems.hex_62.hex_98.Thm_GlobalTheory_ProductChart_exists_deriv_prod
import Theorems.hex_ff.hex_9d.Thm_GlobalTheory_ProductChart_ip_self
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_ProductChart_coords_sum
import Theorems.hex_4d.hex_1a.Thm_GlobalTheory_ProductChart_norm_coords_le
import Theorems.hex_fd.hex_0f.Thm_GlobalTheory_ProductChart_exists_inj_near_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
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
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory
open GlobalTheory.ProductChart
open scoped Matrix.Norms.Frobenius
open GlobalTheory.NearUnitaryExp
variable {n : ℕ}
variable {ε : Fin n → Bool}
open Metric Filter Topology
namespace GlobalTheory.ProductChart
theorem _root_.solution {s lam : ℝ} {E : Fin (n ^ 2) → Matrix (Fin n) (Fin n) ℂ}
    (hG : ∀ i, inG ε (E i)) (hE : ∀ i j, ip (E i) (E j) = if i = j then 1 else 0) (hs : 0 ≤ s)
    (Θ : EuclideanSpace ℝ (Fin (n ^ 2)) → UJ ε)
    (hΘ : ∀ y, uMat (Θ y) = (List.ofFn fun i => NormedSpace.exp (y i • E i)).prod)
    (t : EuclideanSpace ℝ (Fin (n ^ 2))) (ht : ∀ i, |t i| ≤ s)
    (hl : lam < 1 - n * (Real.exp (2 * n ^ 2 * s) - 1)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ g : UJ ε, ‖uMat g - 1‖ ≤ lam * r → Θ t * g ∈ Θ '' closedBall t r := by
  have hE1 : ∀ i, ‖E i‖ ≤ 1 := fun i => by
    have := hE i i
    rw [ip_self, if_pos rfl] at this
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this.le
  obtain ⟨L, B, h1, -, -, h4, h5⟩ := exists_deriv_prod hs t (n ^ 2) E
    (fun i => EuclideanSpace.proj i) hE1 ht
  obtain ⟨ρ, hρ, hinj⟩ := exists_inj_near_one hG hE
  have h4' : HasStrictFDerivAt (fun y => uMat (Θ y)) L t := by
    simp only [hΘ]; exact h4
  have h1' : B * uMat (Θ t) = 1 := by rw [hΘ]; exact h1
  have hB : B = uMat (Θ t)⁻¹ := by
    have : uMat (Θ t) * uMat (Θ t)⁻¹ = 1 := by simp [uMat]
    rw [← mul_one B, ← this, ← mul_assoc, h1', one_mul]
  set δ : ℝ := n * (Real.exp (2 * n ^ 2 * s) - 1) with hδ
  have he0 : 0 ≤ Real.exp (2 * n ^ 2 * s) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  have hδ0 : 0 ≤ δ := by positivity
  have h6 := h4'.const_mul B
  have h7 := (coords E).hasStrictFDerivAt.comp t h6
  obtain ⟨S, hS, hap⟩ := h7.approximates_deriv_on_nhds (c := ⟨1 - δ - lam, by linarith⟩)
    (Or.inr (by change (0 : ℝ) < 1 - δ - lam; exact sub_pos.2 hl))
  have hlin : ∀ v, ‖coords E (B * L v) - v‖ ≤ δ * ‖v‖ := by
    intro v
    have a1 : coords E (B * L v) - v = coords E (B * L v - ∑ i, v i • E i) := by
      rw [map_sub, coords_sum hE]
    have a2 : ∑ i, |v i| ≤ n * ‖v‖ := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
      refine sq_sum_le_card_mul_sum_sq.trans ?_
      rw [mul_pow, EuclideanSpace.real_norm_sq_eq]
      simp
    rw [a1]
    refine (norm_coords_le hE _).trans ((h5 v).trans ?_)
    rw [hδ, mul_comm (n : ℝ), mul_assoc _ (n : ℝ)]
    push_cast
    exact mul_le_mul_of_nonneg_left a2 he0
  have hap' : ApproximatesLinearOn (fun y => coords E (B * uMat (Θ y)))
      (ContinuousLinearMap.id ℝ _) S ⟨1 - lam, by linarith⟩ := by
    intro x hx y hy
    have a1 := hap x hx y hy
    have a2 := hlin (x - y)
    have a3 := norm_add_le (coords E (B * uMat (Θ x)) - coords E (B * uMat (Θ y)) - coords E (B * L (x - y)))
      (coords E (B * L (x - y)) - (x - y))
    change ‖coords E (B * uMat (Θ x)) - coords E (B * uMat (Θ y)) - coords E (B * L (x - y))‖ ≤
      (1 - δ - lam) * ‖x - y‖ at a1
    change ‖coords E (B * uMat (Θ x)) - coords E (B * uMat (Θ y)) - (x - y)‖ ≤ (1 - lam) * ‖x - y‖
    rw [sub_add_sub_cancel] at a3
    linarith
  let inv : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (n ^ 2)))).NonlinearRightInverse :=
    ⟨id, 1, fun y => by simp, fun y => rfl⟩
  have hS2 : {y | ‖B * uMat (Θ y) - 1‖ ≤ ρ} ∈ 𝓝 t := by
    have := h6.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hρ)
    filter_upwards [this] with y hy
    simpa [h1', dist_eq_norm] using hy
  have e1 := (eventually_closedBall_subset (inter_mem hS hS2)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have e2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), lam * r ≤ ρ := by
    have : Tendsto (fun r : ℝ => lam * r) (𝓝 0) (𝓝 (lam * 0)) := tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at this
    exact (this.eventually (ge_mem_nhds hρ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [e1, e2, self_mem_nhdsWithin] with r hr1 hr2 hr3 g hg
  have hsurj := hap'.surjOn_closedBall_of_nonlinearRightInverse inv (le_of_lt hr3)
    (hr1.trans Set.inter_subset_left)
  obtain ⟨y, hy, hyg⟩ := @hsurj (coords E (uMat g)) (by
    rw [mem_closedBall, dist_eq_norm, h1', ← map_sub]
    refine (norm_coords_le hE _).trans (hg.trans (le_of_eq ?_))
    change lam * r = (((1 : NNReal) : ℝ)⁻¹ - (1 - lam)) * r
    simp)
  refine ⟨y, hy, ?_⟩
  have hm : B * uMat (Θ y) = uMat ((Θ t)⁻¹ * Θ y) := by rw [hB]; rfl
  have := hinj (B * uMat (Θ y)) (uMat g) (by rw [hm]; exact ((Θ t)⁻¹ * Θ y).2) g.2
    (hr1 hy).2 (hg.trans hr2) hyg
  rw [hm] at this
  have : (Θ t)⁻¹ * Θ y = g := Subtype.ext (Units.ext this)
  rw [← this, mul_inv_cancel_left]
end GlobalTheory.ProductChart
