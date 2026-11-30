-- Prove2me | solution 1 for GroundTheory.Automorphic.Sobolev.sqrt_sum_sq_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T13:41:37.45104+00:00
-- url     : https://prove2.me/submissions/d762841e-33ec-484a-8598-4bba4457a643

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_77.hex_88.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCutoff
import Theorems.hex_4c.hex_2f.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_sum_le
import Theorems.hex_2e.hex_b8.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_mono_abs
import Theorems.hex_48.hex_28.Thm_GroundTheory_Automorphic_Sobolev_sqrt_sum_sq_const_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open MeasureTheory
open scoped ContDiff Nat
noncomputable section
variable {ι : Type*} [Fintype ι]
namespace GroundTheory.Automorphic.Sobolev
theorem _root_.solution {ι τ : Type*} [Fintype ι] (T : Finset τ) (x : ι → ℝ) (c : τ → ℝ)
    (y : τ → ι → ℝ) (hc : ∀ t ∈ T, 0 ≤ c t) (hx : ∀ i, |x i| ≤ ∑ t ∈ T, c t * y t i) :
    Real.sqrt (∑ i, x i ^ 2) ≤ ∑ t ∈ T, c t * Real.sqrt (∑ i, y t i ^ 2) := by
  calc Real.sqrt (∑ i, x i ^ 2) ≤ Real.sqrt (∑ i, (∑ t ∈ T, c t * y t i) ^ 2) :=
        sqrt_sum_sq_mono_abs hx
    _ ≤ ∑ t ∈ T, Real.sqrt (∑ i, (c t * y t i) ^ 2) := sqrt_sum_sq_sum_le T _
    _ = ∑ t ∈ T, c t * Real.sqrt (∑ i, y t i ^ 2) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [sqrt_sum_sq_const_mul, abs_of_nonneg (hc t ht)]
end GroundTheory.Automorphic.Sobolev
