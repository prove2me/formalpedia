-- Prove2me | solution 1 for GlobalTheory.KernHol.split_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:06:59.605512+00:00
-- url     : https://prove2.me/submissions/804ce5b0-266a-4525-802d-9f4f59ad684f

import Mathlib
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PolyDerivVanishesOfTranslationInvariance
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Definitions.hex_1c.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DblZMemHn
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RealPlaceKernelHolomorphicWeightRowHighest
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
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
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
variable {r : ℕ}
namespace GlobalTheory.KernHol
theorem _root_.solution {p q : ℕ} (hr : p + q = r) (N M : Matrix (Fin r) (Fin r) ℂ) (t : ℂ)
    (h : t • (diagonal (fun a : Fin r => (-(sgn p a : ℝ) : ℂ)) * N +
      N * diagonal (fun a : Fin r => (-(sgn p a : ℝ) : ℂ))) = M) (α β : Fin r → ℂ) :
    t * (β ⬝ᵥ N *ᵥ α) = -(1 / 2) * (β ⬝ᵥ M *ᵥ fun a => if (a : ℕ) < p then α a else -α a) +
      t * (∑ i, ∑ j, N (rowIdx hr (.inl i)) (rowIdx hr (.inr j)) * β (rowIdx hr (.inl i)) *
        α (rowIdx hr (.inr j))) +
      t * (∑ i, ∑ j, N (rowIdx hr (.inr j)) (rowIdx hr (.inl i)) * α (rowIdx hr (.inl i)) *
        β (rowIdx hr (.inr j))) := by
  have h1 (i : Fin q) : ¬ (rowIdx hr (.inl i) : ℕ) < p := by simp
  have h2 (j : Fin p) : (rowIdx hr (.inr j) : ℕ) < p := by
    have := j.isLt; rw [rowIdx_inr]; omega
  have e (f : Fin r → ℂ) : ∑ a, f a = ∑ i, f (rowIdx hr (.inl i)) + ∑ j, f (rowIdx hr (.inr j)) := by
    rw [← (rowIdx hr).sum_comp, Fintype.sum_sum_type]
  have hB (N : Matrix (Fin r) (Fin r) ℂ) (α : Fin r → ℂ) : β ⬝ᵥ N *ᵥ α = ∑ a, ∑ b, β a * N a b * α b := by
    simp only [dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  have hM (a b) : M a b = t * (-(sgn p a : ℝ) * N a b + N a b * -(sgn p b : ℝ)) := by
    rw [← h, Matrix.smul_apply, Matrix.add_apply, diagonal_mul, mul_diagonal, smul_eq_mul]
  rw [hB, hB, Finset.sum_comm (f := fun i j => N (rowIdx hr (.inr j)) (rowIdx hr (.inl i)) * _ * _)]
  simp only [e, hM, sgn, h1, h2, if_true, if_false, mul_add, Finset.mul_sum,
    Finset.sum_add_distrib]
  have c2 {m m' : ℕ} (f f' : Fin m → Fin m' → ℂ) (h : ∀ a b, f a b = f' a b) :
      ∑ a, ∑ b, f a b = ∑ a, ∑ b, f' a b := by simp only [h]
  have key (a b c d a' b' c' d' e f : ℂ) (k1 : a = a') (k2 : b' = 0) (k3 : c' = 0) (k4 : d = d')
      (k5 : b = e) (k6 : c = f) : a + b + (c + d) = a' + b' + (c' + d') + e + f := by
    rw [k1, k2, k3, k4, k5, k6]; ring
  refine key _ _ _ _ _ _ _ _ _ _ (c2 _ _ fun _ _ => ?_)
    (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_)
    (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_) (c2 _ _ fun _ _ => ?_)
    (c2 _ _ fun _ _ => ?_) (c2 _ _ fun _ _ => ?_) <;> push_cast <;> ring
end GlobalTheory.KernHol
