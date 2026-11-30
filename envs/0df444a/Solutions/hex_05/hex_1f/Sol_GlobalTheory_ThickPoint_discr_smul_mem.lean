-- Prove2me | solution 1 for GlobalTheory.ThickPoint.discr_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:31:36.85019+00:00
-- url     : https://prove2.me/submissions/5c0fd242-d1a5-4d20-9134-ee806d1776c6

import Mathlib
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_a4.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajorantOperators
import Definitions.hex_68.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_QuadraticCoefficientForms
import Definitions.hex_1a.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_HermitianTraceFormVanishing
import Definitions.hex_9a.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_DiscriminantEstimates_DiscriminantTheorems_ScaledBoundInequality
import Definitions.hex_bd.hex_da.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MinimumGrowthBounds
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TraceHermNondegenerate
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_df.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThickPointHyperbolic
import Theorems.hex_24.hex_92.Thm_GlobalTheory_DualFamily_isIntegral_cc
import Theorems.hex_ad.hex_b4.Thm_GlobalTheory_TraceDualMin_cc_cc
import Theorems.hex_6b.hex_01.Thm_GlobalTheory_TraceDualMin_herm_smul_left
import Theorems.hex_e8.hex_ee.Thm_GlobalTheory_TraceDualMin_herm_smul_right
import Theorems.hex_0a.hex_0e.Thm_GlobalTheory_TraceDualMin_isIntegral_cc
import Theorems.hex_fd.hex_1e.Thm_GlobalTheory_TraceDualMin_mem_inv_different
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left
import Theorems.hex_27.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_right
import Theorems.hex_1f.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_FD_IntegralTraceNormBounds_cc_cc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD Module Submodule
open scoped nonZeroDivisors
open GlobalTheory
open GlobalTheory.ThickPoint
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.ThickPoint
theorem _root_.solution (X : DataX E r) (u : Fin r → E)
    (htr : ∀ y ∈ X.L', ∃ k : ℤ, Algebra.trace ℚ E (herm X.Gm u y) = k) :
    ((discr E : ℤ) : E) • u ∈ X.L' := by
  set D : FractionalIdeal (𝓞 E)⁰ E := (differentIdeal ℤ (𝓞 E) : FractionalIdeal (𝓞 E)⁰ E) with hD
  have hD0 : D ≠ 0 := FractionalIdeal.coeIdeal_ne_zero.mpr differentIdeal_ne_bot
  have h1 : ∀ y ∈ X.L', herm X.Gm u y ∈ D⁻¹ := by
    intro y hy
    refine TraceDualMin.mem_inv_different fun a => ?_
    obtain ⟨k, hk⟩ := htr _ (X.L'.smul_mem
      (⟨cc (a : E), TraceDualMin.isIntegral_cc a.isIntegral_coe⟩ : 𝓞 E) hy)
    refine ⟨k, ?_⟩
    rw [← hk]
    change _ = Algebra.trace ℚ E (herm X.Gm u (cc (a : E) • y))
    rw [HermitianTraceFormVanishing.herm_smul_right, HermitianTraceFormVanishing.cc_cc, mul_comm]
  have hδ : ((discr E : ℤ) : E) ∈ D := by
    have := FractionalIdeal.mem_coeIdeal_of_mem (𝓞 E)⁰ (P := E)
      (NumberField.discr_mem_differentIdeal E (𝓞 E))
    rwa [map_intCast] at this
  refine X.L'_dual _ fun y hy => ?_
  rw [HermitianTraceFormVanishing.herm_smul_left]
  have := FractionalIdeal.mul_mem_mul hδ (h1 y hy)
  rw [mul_inv_cancel₀ hD0] at this
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff _).mp this
  rw [← hb]
  exact b.isIntegral_coe
end GlobalTheory.ThickPoint
