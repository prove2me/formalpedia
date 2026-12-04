-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_chartPrimeB_isPrime_6d1dbc3b85c8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T10:53:16.1597+00:00
-- url     : https://prove2.me/submissions/fc61c30b-0151-408e-9ee9-e3d3594af4a8

import Mathlib
import Definitions.hex_8b.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointLengthSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_24.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallSectionsNonzero
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_43.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveVerticalPointChart
import Theorems.hex_0b.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_mem_chartPrime_iff_040f14b236b3
import Theorems.hex_91.hex_63.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointChart_mem_chartPrimeB_52d77bd3ca1d
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_f3.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_one_62c28c716664
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_54.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SmallSectionsNonzero_isMultiHomog_mul_50a9cdf7986e
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_c9.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_one_6a94195931fa
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul
import Theorems.hex_f6.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
theorem _root_.solution (y : (Σ k, ι k) → Ω) {c : ∀ k, ι k} {W : Ideal (MRing ι)}
    (hPW : mCoordIdeal y ≤ W) (hWp : W.IsPrime) (hc : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ W)
    (hyc : ∀ k, y ⟨k, c k⟩ ≠ 0) : (chartPrimeB y c W hyc).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    have h1 := (mem_chartPrime_iff y hPW hWp hc (r := ((1 : curveRing y) : Ω)) (e := 0) (k := 1)
      Inter.AvoidRing.isMultiHomog_one (by simp)).mp (mem_chartPrimeB.mp h)
    exact hWp.ne_top ((Ideal.eq_top_iff_one W).mpr h1)
  · intro a b hab
    obtain ⟨e, k, hk, ha⟩ := exists_rep y hyc (mem_chart y hyc a)
    obtain ⟨e', k', hk', hb⟩ := exists_rep y hyc (mem_chart y hyc b)
    have hkk : k * k' ∈ W := (mem_chartPrime_iff y hPW hWp hc (r := ((a * b : curveRing y) : Ω))
      (Inter.AvoidRing.isMultiHomog_mul hk hk') (by
        rw [Subring.coe_mul, map_mul, prod_pow_add]
        linear_combination ((b : Ω) * ∏ k, y ⟨k, c k⟩ ^ e' k) * ha + (aeval y k) * hb)).mp
      (mem_chartPrimeB.mp hab)
    rcases hWp.mem_or_mem hkk with h | h
    · exact Or.inl ⟨e, k, hk, h, ha⟩
    · exact Or.inr ⟨e', k', hk', h, hb⟩
end GroundTheory.Heights₂.Heights.Targets.CurveVerticalPointChart
