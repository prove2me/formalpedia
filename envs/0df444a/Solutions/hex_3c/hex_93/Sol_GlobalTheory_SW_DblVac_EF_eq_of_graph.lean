-- Prove2me | solution 1 for GlobalTheory.SW.DblVac.EF_eq_of_graph
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:28:01.354284+00:00
-- url     : https://prove2.me/submissions/68abc28f-6077-49c9-8ac4-36ee012941ff

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_e0.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RelIndexDualSubmoduleInfOfSelfDual
import Definitions.hex_9e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBounds
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_d1.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledLatticeSplit
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_07.hex_64.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionSpecStatement
import Definitions.hex_ea.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledThetaTestFunctionSesquilinearHeisenbergStatement
import Definitions.hex_13.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledHermitianTestFunctionZeroAndNormStatement
import Definitions.hex_6f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DoubledVacuumEqHermitianCharacter
import Theorems.hex_21.hex_b6.Thm_GlobalTheory_SW_DblVac_EF_eq_trace
import Theorems.hex_e8.hex_2f.Thm_GlobalTheory_SW_DblVac_pair_comm_skew
import Theorems.hex_92.hex_9d.Thm_GlobalTheory_IsLatticeEmb_extend_apply
import Theorems.hex_dd.hex_00.Thm_GlobalTheory_SW_DiagSplit_pair_add_left
import Theorems.hex_54.hex_6f.Thm_GlobalTheory_SW_DiagSplit_pair_add_right
import Theorems.hex_fc.hex_61.Thm_GlobalTheory_SW_DiagSplit_pair_sub_left
import Theorems.hex_5c.hex_ad.Thm_GlobalTheory_SW_DiagSplit_pair_sub_right
import Theorems.hex_b3.hex_23.Thm_GlobalTheory_SW_DiagSplit_pair_vecMul
import Theorems.hex_05.hex_1a.Thm_GlobalTheory_SW_HAct_skew
import Theorems.hex_31.hex_92.Thm_GlobalTheory_SkewModel_hypForm_apply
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
import Theorems.hex_b4.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_I2_actE_apply
import Theorems.hex_fe.hex_de.Thm_ReciprocityTheory_L2DbarEstimates_E_pair
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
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
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_succ
attribute [local simp] ReciprocityTheory.MultiplicativeHeights.SemiDegIdx.consZero_zero


section
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.SW.DblVac
section General
end General
section Ip
variable {K κ ι : Type} [Field K] [NumberField K] [Fintype κ] [Fintype ι]
  {φ φ' ψ ψ' : Matrix κ ι K → ℂ}
end Ip
section Law
open DiagSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ} {X : Data E r}
private lemma pair_smul_left' (c : E) (x y : Fin r → E) : pair (c • x) y = c * pair x y := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
private lemma pair_smul_right_eq_cc_mul (c : E) (x y : Fin r → E) : pair x (c • y) = cc c * pair x y := by
  simp only [pair, Pi.smul_apply, smul_eq_mul, ReciprocityTheory.ChartRestriction.G.FD.cc, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring
end Law
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
end Main
end GlobalTheory.SW.DblVac
end

set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.DblVac
open DiagSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r n : ℕ} {X : Data E r}
namespace GlobalTheory.SW.DblVac
theorem _root_.solution (w : E) {β : Matrix (Fin r) (Fin r) E} (hβ : ccT β = β) {y₁ y₂ : Fin r → E}
    (h : (1 / 2 : E) • ((y₁ + y₂) ᵥ* skew X) = (y₁ - y₂) ᵥ* β) :
    EF X y₁ (w • y₁) = EF X y₂ (w • y₂) := by
  rw [EF_eq_trace, EF_eq_trace, pair_smul_right_eq_cc_mul, pair_smul_right_eq_cc_mul]
  suffices hq : pair (y₁ ᵥ* skew X) y₁ = pair (y₂ ᵥ* skew X) y₂ by rw [hq]
  have e1 : pair ((y₁ - y₂) ᵥ* β) (y₁ - y₂) = pair (y₁ - y₂) ((y₁ - y₂) ᵥ* β) := by
    rw [pair_vecMul, hβ]
  rw [← h, pair_smul_left', pair_smul_right_eq_cc_mul] at e1
  have h2 : cc (1 / 2 : E) = 1 / 2 := by simp [ReciprocityTheory.ChartRestriction.G.FD.cc]
  rw [h2] at e1
  have e2 := pair_comm_skew (X := X) (y₁ - y₂) (y₁ + y₂)
  simp only [Matrix.add_vecMul, Matrix.sub_vecMul, pair_add_left, pair_sub_left, pair_add_right,
    pair_sub_right] at e1 e2
  linear_combination e1 + (1 / 2 : E) * e2
end GlobalTheory.SW.DblVac
