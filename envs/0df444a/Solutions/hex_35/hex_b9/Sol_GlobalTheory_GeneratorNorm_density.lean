-- Prove2me | solution 1 for GlobalTheory.GeneratorNorm.density
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:37:59.793523+00:00
-- url     : https://prove2.me/submissions/33c9342d-cd8f-435a-a0ad-0a982659e71c

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_b1.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifExpUnique
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_75.hex_22.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_WeilEqIffHermFormEqComplex
import Definitions.hex_ab.hex_be.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAddFundamentalDomainLatticeDomain
import Definitions.hex_1e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaL2FamilyUniformCompare
import Theorems.hex_6a.hex_2c.Thm_GlobalTheory_GeneratorNorm_re_hermForm_add
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.GeneratorNorm
open MeasureTheory
variable {g : ℕ} {ι L : Type} [AddCommGroup L]
namespace GlobalTheory.GeneratorNorm
theorem _root_.solution (P : L →+ (Fin g → ℂ)) {Hm : Matrix (Fin g) (Fin g) ℂ} (hH : Hm.IsHermitian)
    (U : ι → (Fin g → ℂ) → Prop) (Uo : ∀ j, IsOpen {z | U j z}) (Uc : ∀ z, ∃ j, U j z)
    (Up : ∀ j z a, U j z → U j (z + P a)) (fr S : ι → (Fin g → ℂ) → ℂ) (θ : (Fin g → ℂ) → ℂ)
    (d : ∀ j, DifferentiableOn ℂ (fr j) {z | U j z}) (dS : ∀ j, DifferentiableOn ℂ (S j) {z | U j z})
    (n : ∀ j z, U j z → fr j z ≠ 0)
    (p : ∀ a j z, U j z → ‖fr j z‖ =
      Real.exp (Real.pi * (hermForm Hm z (P a)).re + Real.pi / 2 * (hermForm Hm (P a) (P a)).re) * ‖fr j (z + P a)‖)
    (Sp : ∀ a j z, S j (z + P a) = S j z) (hθ : ∀ j z, U j z → S j z = θ z * fr j z) :
    Continuous (fun z => ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re)) ∧
      ∀ a z, ‖θ (z + P a)‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm (z + P a) (z + P a)).re) =
        ‖θ z‖ ^ 2 * Real.exp (-Real.pi * (hermForm Hm z z).re) := by
  constructor
  · have hc : Continuous θ := continuous_iff_continuousAt.2 fun z => by
      obtain ⟨j, hj⟩ := Uc z
      have hm : {w | U j w} ∈ nhds z := (Uo _).mem_nhds hj
      refine (((dS j).differentiableAt hm).continuousAt.div ((d j).differentiableAt hm).continuousAt
        (n _ _ hj)).congr ?_
      filter_upwards [hm] with w hw
      rw [Pi.div_apply, hθ j w hw, mul_div_cancel_right₀ _ (n j w hw)]
    have hh : Continuous fun z : Fin g → ℂ => hermForm Hm z z := by
      unfold hermForm
      exact continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_star)
    fun_prop
  · intro a z
    obtain ⟨j, hj⟩ := Uc z
    have h1 := congrArg norm (Sp a j z)
    rw [hθ j z hj, hθ j _ (Up j z a hj), norm_mul, norm_mul, p a j z hj, ← mul_assoc] at h1
    have h2 := mul_right_cancel₀ (norm_ne_zero_iff.2 (n _ _ (Up j z a hj))) h1
    rw [h2, re_hermForm_add hH, mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
end GlobalTheory.GeneratorNorm
