-- Prove2me | solution 1 for PositivityTheory.UnitarySelfGeneration.GP.levi_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:00:18.598822+00:00
-- url     : https://prove2.me/submissions/b918ae08-77a2-48ba-88b8-2b096bf43ca0

import Definitions.hex_b9.hex_12.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSncModel
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_45.hex_da.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_ContinuousAtOfClosedRel
import Definitions.hex_f7.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedB
import Definitions.hex_49.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_FsMetricFinIsSemipositive
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1a.hex_e4.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_FderivAffCoordZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.PB Filter Topology
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open PositivityTheory PositivityTheory.UnitarySelfGeneration
open PositivityTheory.UnitarySelfGeneration.GP
open ReciprocityTheory.AnForm
namespace PositivityTheory.UnitarySelfGeneration.GP
theorem _root_.solution {κ : Type} [Fintype κ] {K : Type} (s : Finset K) (f : K → (κ → ℂ) → ℝ) (z w : κ → ℂ)
    (hf : ∀ k, ContDiffAt ℝ 2 (f k) z) : levi (fun y => ∑ k ∈ s, f k y) z w = ∑ k ∈ s, levi (f k) z w := by
  have hd : ∀ k, ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ (f k) y := fun k =>
    ((hf k).eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hd2 : ∀ k, DifferentiableAt ℝ (fderiv ℝ (f k)) z := fun k =>
    ((hf k).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hEq : fderiv ℝ (fun y => ∑ k ∈ s, f k y) =ᶠ[𝓝 z] fun y => ∑ k ∈ s, fderiv ℝ (f k) y := by
    filter_upwards [(Filter.eventually_all_finset s).2 (fun k _ => hd k)] with y hy
    have h1 := fderiv_sum hy
    rwa [show (∑ i ∈ s, f i) = fun y => ∑ k ∈ s, f k y from by ext; simp] at h1
  have h2 := fderiv_sum (fun k (_ : k ∈ s) => hd2 k)
  rw [show (∑ i ∈ s, fderiv ℝ (f i)) = fun y => ∑ k ∈ s, fderiv ℝ (f k) y from by ext; simp] at h2
  unfold levi
  rw [hEq.fderiv_eq, h2]
  simp only [ContinuousLinearMap.sum_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_div]
end PositivityTheory.UnitarySelfGeneration.GP
