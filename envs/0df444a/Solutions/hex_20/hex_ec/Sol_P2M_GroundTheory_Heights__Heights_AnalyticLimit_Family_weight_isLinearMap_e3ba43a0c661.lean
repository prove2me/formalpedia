-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_weight_isLinearMap_e3ba43a0c661
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:18:48.217354+00:00
-- url     : https://prove2.me/submissions/f2037288-6c54-4c03-997b-020a6bcb8eb4

import Mathlib
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_86.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_KaehlerBound
import Definitions.hex_0f.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_LinearWeights
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
variable {D : ℕ} {X : Type*} [TopologicalSpace X] {A : FinHolAtlas D X}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace Family
theorem _root_.solution (F : Family A) {Λ : Type*} [AddCommGroup Λ] [Module ℝ Λ]
    (φ₀ φc : Λ →ₗ[ℝ] (X → ℝ)) (c : Λ →ₗ[ℝ] (Fin F.m → ℝ)) (t : ℝ) :
    IsLinearMap ℝ (F.weight φ₀ φc c t) where
  map_add a b := by
    funext x
    simp only [Family.weight, map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul s a := by
    funext x
    simp only [Family.weight, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    ring
end Family
end GroundTheory.Heights₂.Heights.AnalyticLimit
