-- Prove2me | solution 1 for GlobalTheory.Phase.Mult.isMu_multiplier_sq_mul_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:13:34.635117+00:00
-- url     : https://prove2.me/submissions/afbcbe3b-e30d-45fe-88f2-ff669ae61020

import Mathlib
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_6c.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_ThetaSpanAdjoint
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_56.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariant
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplectic
import Definitions.hex_69.hex_89.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledRowTestFunctionPropertiesStatement
import Definitions.hex_33.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ComplexPhaseCalculusRootOfUnity
import Definitions.hex_5f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HeisenbergVacuumProjectionRootOfUnityPhasesStatement
import Definitions.hex_64.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalSymplecticUnitaryColumnsStatement
import Definitions.hex_2a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RootOfUnityPhaseVacuumSiegelThetaTransformStatement
import Definitions.hex_60.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MultiplierSqMulDetUnitaryColumnChange
import Theorems.hex_0d.hex_98.Thm_P2M_GlobalTheory_Phase_Mult_thS_smul__b821b007031e
import Theorems.hex_d3.hex_a7.Thm_GlobalTheory_Phase_Mult_isMu_of_fixed
import Theorems.hex_eb.hex_85.Thm_GlobalTheory_Phase_Mult_isUnit_hMat_of_siegel
import Theorems.hex_40.hex_60.Thm_GlobalTheory_Phase_Mult_norm_det_unitary
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
import Theorems.hex_df.hex_22.Thm_GlobalTheory_T_exists_rational_symplectic_unitary_columns
import Theorems.hex_a5.hex_f8.Thm_GlobalTheory_T_heisenbergVacuum_projection_rootOfUnity_phases
import Theorems.hex_d9.hex_d2.Thm_GlobalTheory_ThFr_imInv_eq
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
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_c0.hex_69.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_succ
import Theorems.hex_18.hex_09.Thm_ReciprocityTheory_MultiplicativeHeights_SemiDegIdx_consZero_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.IsLatticeEmb.extend_apply
attribute [local simp] GlobalTheory.SkewModel.hypForm_apply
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.I2.actE_apply
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict GlobalTheory.Phase GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAdjointCongruence
open GlobalTheory GlobalTheory.Phase GlobalTheory.Phase.Mult
namespace GlobalTheory.Phase.Mult
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g : ℕ) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ w : E, IsIntegral ℤ w → w + cc w = 1 → ∀ h : Matrix (Fin n) (Fin n) E, ccT h * h = 1 → ∀ Λ ∈ Vset E n 1, ∀ Λ' ∈ Vset E n 1, ∀ L : Lt E r, SelfD X L → ∀ v : TF n g, IsVac X bas w (tens (stdL E n) L) v → ∀ x ∈ X.dom, ∀ t : ℂ, ‖t‖ = 1 → (∀ z : Fin n → Fin g → ℂ, thA X bas idx (unitv (projA X bas w (tens Λ' L) v)) x (Dict.hAct X idx h z) = t * thA X bas idx (unitv (projA X bas w (tens Λ L) v)) x z) → IsMu (t ^ 2 * ∏ i : Fin g, rowType X (idx i) h.det) := by
  intro E _ _ _ r X g bas idx n hS hn w hw hwc h hu Λ hΛ Λ' hΛ' L hL v hv x hx t ht H
  obtain ⟨u, hu1, hU⟩ := GlobalTheory.T.heisenbergVacuum_projection_rootOfUnity_phases E r X g bas idx n hS hn w hw hwc L hL v hv
  obtain ⟨s, hs, hsx⟩ := GlobalTheory.T.exists_rational_symplectic_unitary_columns E r X g bas idx n hS hn h hu
  obtain ⟨hτ, hfix, hdet, hvec⟩ := hsx x hx
  obtain ⟨-, hpv, -⟩ := hU Λ hΛ
  obtain ⟨hvac', hpv', -⟩ := hU Λ' hΛ'
  have hMu : IsUnit (hMat X bas idx x).det := isUnit_hMat_of_siegel X bas idx x hτ
  have hd1 : ‖∏ i : Fin g, rowType X (idx i) h.det‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun i _ => norm_det_unitary hu _
  have hψ'0 : u • unitv (projA X bas w (tens Λ' L) v) ≠ 0 := by
    intro h0
    have hu0 : u ≠ 0 := by
      intro h
      rw [h, norm_zero] at hu1
      exact zero_ne_one hu1
    have hz : unitv (projA X bas w (tens Λ' L) v) = 0 := by
      funext y
      have := congrFun h0 y
      simpa [hu0] using this
    have h1 : ip (unitv (projA X bas w (tens Λ' L) v)) (unitv (projA X bas w (tens Λ' L) v)) = 1 :=
      hvac'.2.1
    rw [hz] at h1
    simp [GlobalTheory.SW.ip, GlobalTheory.SW.haar, GlobalTheory.SW.haarAt] at h1
  refine isMu_of_fixed hτ hs hfix hdet hd1 ht hpv hpv' hψ'0 ?_
  intro ζ ζ' hζ'
  obtain ⟨z, hz⟩ : ∃ z : Fin n → Fin g → ℂ, ∀ k, hMat X bas idx x *ᵥ z k = fun i => ζ (k, i) :=
    ⟨fun k => (hMat X bas idx x)⁻¹ *ᵥ fun i => ζ (k, i), fun k => by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hMu, Matrix.one_mulVec]⟩
  have hζ : (fun p : Fin n × Fin g => (hMat X bas idx x *ᵥ z p.1) p.2) = ζ := by
    funext p
    rw [hz p.1]
  have hz' : ∀ k, hMat X bas idx x *ᵥ Dict.hAct X idx h z k = fun i => ζ' (k, i) := by
    intro k
    funext i
    have := congrFun (hvec z) (k, i)
    rw [hζ, ← hζ'] at this
    exact this.symm
  have H1 := H z
  simp only [GlobalTheory.SW.thA, hz, hz', imInv_eq] at H1
  rw [thS_smul', thS_smul']
  have hne := pow_ne_zero (n / 2) hMu.ne_zero
  have H2 := mul_left_cancel₀ hne (by rw [← _root_.mul_assoc, H1]; ring :
    (hMat X bas idx x).det ^ (n / 2) *
      (cexp (Real.pi / 2 * ∑ k, (fun i => ζ' (k, i)) ⬝ᵥ ((tauMat X bas idx x).map fun z => (z.im : ℂ))⁻¹ *ᵥ
          (fun i => ζ' (k, i))) * thS (unitv (projA X bas w (tens Λ' L) v)) (tauMat X bas idx x)
          (fun k i => ζ' (k, i))) =
    (hMat X bas idx x).det ^ (n / 2) *
      (t * (cexp (Real.pi / 2 * ∑ k, (fun i => ζ (k, i)) ⬝ᵥ ((tauMat X bas idx x).map fun z => (z.im : ℂ))⁻¹ *ᵥ
          (fun i => ζ (k, i))) * thS (unitv (projA X bas w (tens Λ L) v)) (tauMat X bas idx x)
          (fun k i => ζ (k, i)))))
  linear_combination u * H2
end GlobalTheory.Phase.Mult
