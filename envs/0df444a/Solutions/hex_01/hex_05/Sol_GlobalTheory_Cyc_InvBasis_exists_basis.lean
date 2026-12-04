-- Prove2me | solution 1 for GlobalTheory.Cyc.InvBasis.exists_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:46.572377+00:00
-- url     : https://prove2.me/submissions/ed739c97-ee5a-41ec-9dfe-3c6f427c0ff3

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_c3.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicPowerSeriesAlgHomActionLaws
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormPowSubOneOfNotDvd
import Definitions.hex_b9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAddValuationFinExt
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Theorems.hex_a8.hex_11.Thm_GlobalTheory_Cyc_InvBasis_exists_sol
import Theorems.hex_e5.hex_23.Thm_GlobalTheory_Cyc_InvBasis_sol_eq_zero
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_Cyc_InvBasis_apply_C
import Theorems.hex_3b.hex_f4.Thm_GlobalTheory_Cyc_InvBasis_norm_sol_le
import Theorems.hex_0d.hex_95.Thm_GlobalTheory_Cyc_InvBasis_isUnit_det
import Theorems.hex_1c.hex_a1.Thm_GlobalTheory_Cyc_InvBasis_inv_const
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.InvBasis
namespace GlobalTheory.Cyc.InvBasis
theorem _root_.solution {K O : Type} [NormedField K] [IsUltrametricDist K] [CommRing O] {ι : Type} [Fintype ι]
    [DecidableEq ι] (γ : K⟦X⟧ →ₐ[K] K⟦X⟧) (φ : O →+* K) (hφ : ∀ x, ‖φ x‖ ≤ 1) (a : O⟦X⟧)
    (ha : γ X = PowerSeries.map φ a) (hγ : constantCoeff (γ X) = 0) (B : ℕ → ℝ) (hB0 : 1 ≤ B 0)
    (hB : Monotone B) (hu : ∀ n, n ≠ 0 → coeff 1 (γ X) ^ n ≠ 1)
    (hBu : ∀ n, B n ≤ ‖1 - coeff 1 (γ X) ^ (n + 1)‖ * B (n + 1))
    (G : Matrix ι ι O⟦X⟧) (hG : G.map constantCoeff = 1) :
    ∃ U V : Matrix ι ι K⟦X⟧, U * V = 1 ∧ U.map constantCoeff = 1 ∧
      G.map (PowerSeries.map φ) * U.map γ = U ∧
      (∀ c : ι → K⟦X⟧, (G.map (PowerSeries.map φ)).mulVec (fun i => γ (c i)) = c →
        c = U.mulVec fun i => C (constantCoeff (c i))) ∧
      ∀ i j n, ‖coeff n (U i j)‖ ≤ B n ∧ ‖coeff n (V i j)‖ ≤ B n := by
  have hmap : ∀ H : Matrix ι ι O⟦X⟧, H.map constantCoeff = 1 →
      (H.map (PowerSeries.map φ)).map constantCoeff = 1 := fun H hH => by
    ext i j
    have : constantCoeff (H i j) = (1 : Matrix ι ι O) i j := by rw [← hH]; rfl
    rw [Matrix.map_apply, Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hone : ∀ i j, ‖(1 : Matrix ι ι K) i j‖ ≤ 1 := fun i j => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hbd : ∀ H : Matrix ι ι O⟦X⟧, H.map constantCoeff = 1 → ∀ c : ι → K⟦X⟧,
      (∀ i, ‖constantCoeff (c i)‖ ≤ 1) → (H.map (PowerSeries.map φ)).mulVec (fun j => γ (c j)) = c →
      ∀ n i, ‖coeff n (c i)‖ ≤ B n := fun H hH c h0 hc =>
    norm_sol_le γ _ hγ (hmap H hH) (fun i j n d => by
      rw [ha, Matrix.map_apply, ← map_pow, ← map_mul, coeff_map]; exact hφ _) B hB0 hB
      (fun n => hu _ n.succ_ne_zero) hBu c h0 hc
  choose c hc0 hc using fun k => exists_sol γ _ hγ (hmap G hG) hu fun i => (1 : Matrix ι ι K) i k
  set U : Matrix ι ι K⟦X⟧ := Matrix.of fun i k => c k i with hU
  have hU0 : U.map constantCoeff = 1 := by ext i k; exact hc0 k i
  have hGU : G.map (PowerSeries.map φ) * U.map γ = U := by
    ext1 i k; exact congrFun (hc k) i
  have hUV := U.mul_nonsing_inv (isUnit_det U hU0)
  have hVU := U.nonsing_inv_mul (isUnit_det U hU0)
  refine ⟨U, U⁻¹, hUV, hU0, hGU, fun b hb => ?_, fun i j n => ⟨?_, ?_⟩⟩
  · rw [← sub_eq_zero]
    have hγv : (fun j => γ (U.mulVec (fun i => C (constantCoeff (b i))) j)) =
        (U.map γ).mulVec fun i => C (constantCoeff (b i)) := by
      funext j
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, apply_C, Matrix.map_apply]
    refine sol_eq_zero γ _ hγ (hmap G hG) hu _ (fun i => ?_) ?_
    · have : ∀ j, constantCoeff (U i j) = (1 : Matrix ι ι K) i j := fun j => by rw [← hU0]; rfl
      simp [Matrix.mulVec, dotProduct, this, Matrix.one_apply]
    · have : (fun j => γ ((b - U.mulVec fun i => C (constantCoeff (b i))) j)) =
          (fun j => γ (b j)) - (U.map γ).mulVec fun i => C (constantCoeff (b i)) := by
        rw [← hγv]; funext j; simp only [Pi.sub_apply, map_sub]
      rw [this, Matrix.mulVec_sub, hb, Matrix.mulVec_mulVec, hGU]
  · exact hbd G hG (c j) (fun i => by rw [hc0]; exact hone _ _) (hc j) n i
  · have hHG : (G⁻¹).map (PowerSeries.map φ) * G.map (PowerSeries.map φ) = 1 := by
      rw [← Matrix.map_mul, G.nonsing_inv_mul (isUnit_det G hG), Matrix.map_one _ (map_zero _) (map_one _)]
    have h1 : U⁻¹.map γ * U.map γ = 1 := by
      rw [← Matrix.map_mul, hVU, Matrix.map_one _ (map_zero _) (map_one _)]
    have h2 : U.map γ = (G⁻¹).map (PowerSeries.map φ) * U := by
      conv_rhs => rw [← hGU, ← mul_assoc, hHG, one_mul]
    have h3 : U⁻¹.map γ * (G⁻¹).map (PowerSeries.map φ) = U⁻¹ := by
      rw [h2, ← mul_assoc] at h1
      rw [← mul_one (_ * _), ← hUV, ← mul_assoc, h1, one_mul]
    refine hbd (G⁻¹).transpose (by rw [Matrix.transpose_map, inv_const G hG, Matrix.transpose_one]) (U⁻¹ i)
      (fun k => ?_) ?_ n j
    · have : constantCoeff (U⁻¹ i k) = (1 : Matrix ι ι K) i k := by rw [← inv_const U hU0]; rfl
      rw [this]; exact hone _ _
    · rw [Matrix.transpose_map, Matrix.mulVec_transpose]
      funext k
      exact congrFun (congrFun h3 i) k
end GlobalTheory.Cyc.InvBasis
