-- Prove2me | solution 1 for GlobalTheory.HilbertSamuel.Model.exists_mulBound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:37:09.011993+00:00
-- url     : https://prove2.me/submissions/6dcd439d-98c6-4cec-a28d-b8f582a1bcfa

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Definitions.hex_3d.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDataOfPositivity
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_HilbertSamuel_Model_exists_bound
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.ChowHt GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel GlobalTheory
open GlobalTheory GlobalTheory.HilbertSamuel GlobalTheory.HilbertSamuel.Model
variable {F : Type} [Field F] [NumberField F] (G : Geo F)
variable {T : ℕ} (hT : G.D + 1 ≤ T) (β J : ℝ) (hβ : 1 ≤ β)
theorem solution : ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (hβ : 1 ≤ β) (J : ℝ), (data G T hT β J hβ).MulBound fun _ => β := by
  choose c h0 hc using fun (j : ℕ) (σ : F →+* ℂ) => exists_bound (Module.finBasis F (G.global j))
    (Module.finBasis F (G.global (j + 1))) (mulG G j) σ (G.herm σ)
  refine ⟨(∑ j ∈ Finset.range T, ∑ σ, c j σ) ^ 2, fun β h _ J j hj σ w _ f _ g e => ?_⟩
  obtain rfl : g = mulG G j w f := Subtype.ext e
  have h₁ : c j σ ≤ Real.sqrt β := Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ (h0 j σ)
    ((Finset.single_le_sum (fun σ _ => h0 j σ) (Finset.mem_univ σ)).trans
      (Finset.single_le_sum (f := fun j => ∑ σ, c j σ) (fun j _ => Finset.sum_nonneg fun σ _ => h0 j σ)
        (Finset.mem_range.2 hj))) 2).trans h)
  exact (hc j σ w f).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
