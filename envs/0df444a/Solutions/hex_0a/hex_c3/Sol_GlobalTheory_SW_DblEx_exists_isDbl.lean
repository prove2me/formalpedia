-- Prove2me | solution 1 for GlobalTheory.SW.DblEx.exists_isDbl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:19:18.504523+00:00
-- url     : https://prove2.me/submissions/2a008080-e54e-4f09-b6e5-52c23177a614

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Definitions.hex_26.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNetOfThickPoints
import Definitions.hex_c3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThHEqThSDictionary
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_41.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ConjKappa
import Definitions.hex_b1.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaSummableAndDeterminesTestFnStatement
import Definitions.hex_1e.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticSiegelActionMemUpperHalfSpaceAndCocyclStatement
import Definitions.hex_84.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticActionOfPeriodLatticeMapStatement
import Definitions.hex_a1.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelThetaMulConjEqBlockThetaStatement
import Definitions.hex_c9.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticDoubledHermitianCoordinatesStatement
import Definitions.hex_2a.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_GaussianQuadFormRationalCoordsHermitianStatement
import Definitions.hex_fc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DetDoubledCoordinatesToRationalCoordsStatement
import Definitions.hex_d8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariantStatement
import Definitions.hex_31.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplecticStatement
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpec
import Theorems.hex_03.hex_14.Thm_GlobalTheory_SW_DblEx_zetaOf_period
import Theorems.hex_88.hex_0a.Thm_GlobalTheory_SW_DblEx_can_trans
import Theorems.hex_c5.hex_b3.Thm_GlobalTheory_SW_DblEx_nonempty_equiv
import Theorems.hex_79.hex_38.Thm_GlobalTheory_SW_DblEx_quad_blocks
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_SW_Base_isType_data
import Theorems.hex_0b.hex_d9.Thm_GlobalTheory_SW_DblPer_dbl_per
import Theorems.hex_f4.hex_7d.Thm_GlobalTheory_SW_DblPoint_dblZ_mem
import Theorems.hex_56.hex_8a.Thm_GlobalTheory_SW_Dict_isSB_iff
import Theorems.hex_be.hex_b4.Thm_GlobalTheory_SW_Dict_tauOf_mem
import Theorems.hex_04.hex_14.Thm_GlobalTheory_SW_Dict_thH_eq
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_4c.hex_23.Thm_GlobalTheory_SW_crd_vecQ
import Theorems.hex_de.hex_ee.Thm_GlobalTheory_SW_hMat_mulVec_per_crd
import Theorems.hex_a8.hex_03.Thm_GlobalTheory_T_det_doubledCoordinates_to_rationalCoords
import Theorems.hex_29.hex_7a.Thm_GlobalTheory_T_exists_symplectic_doubled_hermitian_coordinates
import Theorems.hex_19.hex_4d.Thm_GlobalTheory_T_gaussian_quadForm_rationalCoords_hermitian
import Theorems.hex_9c.hex_11.Thm_GlobalTheory_T_siegelTheta_mul_conj_eq_blockTheta
import Theorems.hex_d9.hex_d2.Thm_GlobalTheory_ThFr_imInv_eq
import Theorems.hex_3e.hex_67.Thm_GlobalTheory_ThFr_isUnit_det_hMat
import Theorems.hex_41.hex_94.Thm_GlobalTheory_ThFr_tauMat_im_posDef
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblEx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} (X : Data E r)
  (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.SW.DblEx
theorem _root_.solution (hs : IsSympl X bas) (hn : Even n) {φ₁ φ₂ : TF n g} (h₁ : IsSB φ₁)
    (h₂ : IsSB φ₂) : ∃ ψ, IsSB ψ ∧ IsDbl X bas idx φ₁ φ₂ ψ := by
  obtain ⟨e⟩ := nonempty_equiv X idx
  have hΨ := Base.isType_data X
  obtain ⟨F, hF, hFu⟩ := GlobalTheory.T.exists_symplectic_doubled_hermitian_coordinates E r X g bas hs
  obtain ⟨hφ, hprod⟩ := GlobalTheory.T.siegelTheta_mul_conj_eq_blockTheta (Fin n) (Fin g) (Fin g) φ₁ φ₂ h₁ h₂
  obtain ⟨ψ, hψ, H⟩ := can_trans e F hF (by simpa using hn) hφ
  obtain ⟨c, hc⟩ := GlobalTheory.T.det_doubledCoordinates_to_rationalCoords E r X g idx e
  let ψ' : Matrix (Fin n) (Fin r) E → ℂ := fun x => c ^ (n / 2) * ψ ((Dict.ofQEquiv E n r).symm x)
  have hψ' : (fun m : Matrix (Fin n) (QI E r) ℚ => ψ' (ofQ m)) = fun m => c ^ (n / 2) * ψ m := by
    funext m
    exact congrArg (fun t => c ^ (n / 2) * ψ t) ((Dict.ofQEquiv E n r).symm_apply_apply m)
  refine ⟨ψ', ?_, fun x₁ hx₁ x₂ hx₂ z₁ w => ?_⟩
  · rw [Dict.isSB_iff, hψ']
    obtain ⟨R, hR, a, b⟩ := hψ
    exact ⟨R, hR, fun x hx => a x (right_ne_zero_of_mul hx), fun x y hy => congrArg _ (b x y hy)⟩
  obtain ⟨L, hL, hLz⟩ := hc x₁ x₂
  have t₁ : tauMat X bas idx x₁ ∈ Siegel (Fin g) :=
    ⟨tauMat_isSymm idx hs hx₁, tauMat_im_posDef idx hs hx₁⟩
  have t₂ : tauMat X bas idx x₂ ∈ Siegel (Fin g) :=
    ⟨tauMat_isSymm idx hs hx₂, tauMat_im_posDef idx hs hx₂⟩
  obtain ⟨hτ, hth⟩ := hprod _ t₁ _ t₂
  have hZ := DblPoint.dblZ_mem hx₁ hx₂
  set h := Matrix.fromBlocks (hMat X bas idx x₁) 0 0 ((hMat X bas idx x₂).map conj) with hh
  have hdet : h.det = (hMat X bas idx x₁).det * conj (hMat X bas idx x₂).det := by
    rw [hh, det_fromBlocks_zero₂₁, RingHom.map_det]; rfl
  have hu : IsUnit h.det := by
    rw [hdet]; exact (isUnit_det_hMat idx hs hx₁).mul ((isUnit_det_hMat idx hs hx₂).map _)
  have hv : ∀ a b : Fin g → ℂ, h *ᵥ Sum.elim a (star b) =
      Sum.elim (hMat X bas idx x₁ *ᵥ a) (star (hMat X bas idx x₂ *ᵥ b)) := fun a b => by
    rw [hh, fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add]
    congr 1
    funext i
    simp [dotProduct, mulVec]
  have hM : ∀ a, (L * h⁻¹) *ᵥ (h *ᵥ a) = L *ᵥ a := fun a => by
    rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hu, Matrix.mul_one]
  have key := H _ hτ (tauOf X.Ψ (dblZ X x₁ x₂)) (L * h⁻¹) (Dict.tauOf_mem hΨ _ hZ).1 (fun u => by
    obtain ⟨a, b⟩ := hFu u _ _ rfl rfl
    set y₁ := vecQ X bas (Sum.elim (u.1 ∘ Sum.inl) (u.2 ∘ Sum.inl)) with hy₁
    set y₂ := vecQ X bas (Sum.elim (u.1 ∘ Sum.inr) (-(u.2 ∘ Sum.inr))) with hy₂
    have p : qv u.1 + Matrix.fromBlocks (tauMat X bas idx x₁) 0 0
        (-((tauMat X bas idx x₂).map conj)) *ᵥ qv u.2 =
        h *ᵥ Sum.elim (per X x₁ y₁ ∘ idx) (star (per X x₂ y₂ ∘ idx)) := by
      rw [hv, hMat_mulVec_per_crd idx hs hx₁, hMat_mulVec_per_crd idx hs hx₂, hy₁, hy₂,
        crd_vecQ hs, crd_vecQ hs, fromBlocks_mulVec]
      funext i
      rcases i with i | i <;> simp [qv, mulVec, dotProduct]
    obtain ⟨d1, d2, -⟩ := DblPer.dbl_per E r X g bas idx 2 hs even_two x₁ hx₁ x₂ hx₂
      (Matrix.of fun _ => y₁) (Matrix.of fun _ => y₂)
    rw [p, hM, ← zetaOf_period E X.Ψ hΨ 2 r (dblZ X x₁ x₂)
      (Matrix.fromCols (Matrix.of fun _ => y₁) (Matrix.of fun _ => y₂) * dblT X).toCols₁
      (Matrix.fromCols (Matrix.of fun _ => y₁) (Matrix.of fun _ => y₂) * dblT X).toCols₂ 0
      (F u).1 (F u).2 a b, ← funext d1, ← funext d2, hLz]
    rfl) (fun k => h *ᵥ Sum.elim (z₁ k) (w k))
  have hw : ∀ k, h *ᵥ Sum.elim (z₁ k) (w k) = Sum.elim (hMat X bas idx x₁ *ᵥ z₁ k)
      (star (hMat X bas idx x₂ *ᵥ fun i => conj (w k i))) := fun k => by
    rw [← hv]; congr 2; funext i; simp
  have hd2 : ((L * h⁻¹).submatrix e id).det = (L.submatrix e id).det * (h.det)⁻¹ := by
    rw [← Ring.inverse_eq_inv', ← Matrix.det_nonsing_inv, ← Matrix.det_mul]; rfl
  simp only [hM, ← hLz, GlobalTheory.T.gaussian_quadForm_rationalCoords_hermitian E X.Ψ hΨ n r _ hZ, hd2, hL, Fintype.card_fin] at key
  simp only [hw, quad_blocks _ _ t₁ t₂, ← hth, Finset.sum_add_distrib, mul_add,
    Complex.exp_add] at key
  rw [Dict.thH_eq, hψ']
  have e1 : thS (fun m => c ^ (n / 2) * ψ m) (tauOf X.Ψ (dblZ X x₁ x₂))
      (zetaOf X.Ψ (dblz X idx x₁ x₂ z₁ w) (dblz' X idx x₁ x₂ z₁ w)) = c ^ (n / 2) *
      thS ψ (tauOf X.Ψ (dblZ X x₁ x₂))
      (zetaOf X.Ψ (dblz X idx x₁ x₂ z₁ w) (dblz' X idx x₁ x₂ z₁ w)) := by
    simp only [thS, mul_assoc, tsum_mul_left]
  have e2 : kZero X idx x₁ x₂ z₁ w =
      (∏ τ : X.Ψ, ((aLin X x₁ x₂ τ).det * (aAnti X x₁ x₂ τ).det)⁻¹) ^ (n / 2) *
      cexp (π / 2 * ∑ k, 2 * ∑ τ : X.Ψ, dblz' X idx x₁ x₂ z₁ w τ k ⬝ᵥ (imH (dblZ X x₁ x₂ τ))⁻¹ *ᵥ
        dblz X idx x₁ x₂ z₁ w τ k) := by
    rw [kZero, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.prod_pow, ← Finset.mul_sum,
      ← Finset.mul_sum, Finset.sum_comm]
    simp only [inv_pow]
    congr 2
    ring
  rw [e1, e2, thA, thA, imInv_eq, imInv_eq]
  simp only [map_mul, map_pow, ← Complex.exp_conj, map_div₀, conj_ofReal, map_ofNat, map_sum (starRingEnd ℂ)]
  have hne : h.det ^ (n / 2) * (h.det⁻¹) ^ (n / 2) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hu.ne_zero, one_pow]
  rw [mul_pow, mul_pow] at key
  have hp : (hMat X bas idx x₁).det ^ (n / 2) * conj (hMat X bas idx x₂).det ^ (n / 2) =
      h.det ^ (n / 2) := by rw [hdet, mul_pow]
  have fin : ∀ a₁ a₂ d i c P A A₁ A₂ T T₁ T₂ : ℂ, d * i = 1 → a₁ * a₂ = d →
      A₁ * A₂ * (T₁ * T₂) = c * P * i * A * T →
      a₁ * A₁ * T₁ * (a₂ * A₂ * T₂) = P * A * (c * T) := by
    intro a₁ a₂ d i c P A A₁ A₂ T T₁ T₂ p q s
    linear_combination (A₁ * A₂ * T₁ * T₂) * q + d * s + (c * P * A * T) * p
  exact fin _ _ _ _ _ _ _ _ _ _ _ _ hne hp key
end GlobalTheory.SW.DblEx
