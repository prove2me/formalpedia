-- Prove2me | solution 1 for GlobalTheory.KernHol.outer_rmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:19:15.498493+00:00
-- url     : https://prove2.me/submissions/a019b190-f27f-4c91-94f7-a4697eb16e01

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
import Theorems.hex_ce.hex_ef.Thm_P2M_GlobalTheory_KernHol_differentiable_inner__90c81061ebe1
import Theorems.hex_99.hex_62.Thm_GlobalTheory_KernHol_differentiable_kRed
import Theorems.hex_8c.hex_ab.Thm_GlobalTheory_KernHol_kRed_rmul
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_CanTh_polyDeriv_const_mul
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_e6.hex_47.Thm_GlobalTheory_Jet_polyDeriv_comp_clm
import Theorems.hex_7b.hex_78.Thm_GlobalTheory_PerMove_bor_diag_ne
import Theorems.hex_e7.hex_4e.Thm_GlobalTheory_PerMove_rmul_mem_GG
import Theorems.hex_9f.hex_60.Thm_GlobalTheory_ThFr_polyDeriv_triangular
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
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
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c6.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_I2_contDiff_of_diff
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply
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
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory GlobalTheory.KernHol
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g q0 n : ℕ} (X : Data E r)
  (hr : X.p0 + q0 = r) (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.KernHol
theorem _root_.solution {c : X.Ψ → Fin q0 → ℕ} {c' : X.Ψ → Fin X.p0 → ℕ}
    {P : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)} (hP : P ∈ Harm.rowHighest ℂ c c')
    (Q : Harm.Poly ℂ X.Ψ q0 X.p0 (Fin n)) {x x₂ u : Frame X.Ψ r} (hx : x ∈ X.dom) (h₂ : x₂ ∈ X.dom)
    (hu : u ∈ Bor X.Ψ r) :
    polyDeriv P (letterDir X hr idx) (inner₂ X hr idx Q (rmul x u) x₂) 0 =
      bchar (wtOf X hr c c' n) u * polyDeriv P (letterDir X hr idx) (inner₂ X hr idx Q x x₂) 0 := by
  have hF := differentiable_inner₂ X hr idx Q (PerMove.rmul_mem_GG hx hu) h₂
  let φ : (Fin n → Fin g → ℂ) →L[ℂ] (Fin n → Fin g → ℂ) := LinearMap.toContinuousLinearMap
    (LinearMap.pi fun k => ((borMat X u).submatrix idx idx).mulVecLin ∘ₗ LinearMap.proj k)
  have h1 : inner₂ X hr idx Q (rmul x u) x₂ ∘ φ = fun z =>
      (∏ p, (rowFac X (fun τ a => u τ a a) p)⁻¹) ^ (n / 2) * inner₂ X hr idx Q x x₂ z := by
    funext z
    refine Eq.trans ?_ (CanTh.polyDeriv_const_mul _ _ isOpen_univ
      (differentiable_kRed X idx hx h₂ z).differentiableOn _ trivial)
    exact congrArg (polyDeriv Q (letterDir X hr idx) · 0) (funext (kRed_rmul idx hu x x₂ z))
  have h2 : φ ∘ letterDir X hr idx = fun l => ∑ i, borMat X u (rowOf X hr i)
      (rowOf X hr (l.1, l.2.1)) • letterDir X hr idx (i.1, i.2, l.2.2) := by
    funext l k j
    change ((borMat X u).submatrix idx idx *ᵥ letterDir X hr idx l k) j = _
    by_cases hk : k = l.2.2
    · simp only [letterDir, hk, Pi.single_eq_same, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        mulVec_single_one, col_apply, submatrix_apply, Equiv.apply_symm_apply, Prod.mk.eta]
      rw [Finset.sum_eq_single ((rowOf X hr).symm (idx j))]
      · simp
      · intro i _ hi
        rw [Pi.single_eq_of_ne, mul_zero]
        rintro rfl
        simp at hi
      · simp
    · simp [letterDir, hk, -rowOf_apply]
  have h3 := Jet.polyDeriv_comp_clm P (letterDir X hr idx) hF φ 0
  rw [h1, map_zero, h2, polyDeriv_triangular (I2.contDiff_of_diff hF) hP
      (fun i j => borMat X u (rowOf X hr i) (rowOf X hr j)) (borMat_rowOf_eq_zero hr hu),
    CanTh.polyDeriv_const_mul _ _ isOpen_univ
      (differentiable_inner₂ X hr idx Q hx h₂).differentiableOn _ trivial,
    ← bchar_wtOf_mul hr hu c c' n] at h3
  simp only [borMat_diag hu] at h3
  rw [mul_comm (bchar _ _), mul_assoc] at h3
  exact mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _
    (rowFac_ne_zero (fun τ a => PerMove.bor_diag_ne hu τ a) _)) h3.symm
end GlobalTheory.KernHol
