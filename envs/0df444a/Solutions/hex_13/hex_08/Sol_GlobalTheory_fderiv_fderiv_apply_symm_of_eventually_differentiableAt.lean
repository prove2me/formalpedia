-- Prove2me | solution 1 for GlobalTheory.fderiv_fderiv_apply_symm_of_eventually_differentiableAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:06:28.811241+00:00
-- url     : https://prove2.me/submissions/5acca173-c30f-497f-bc9b-fa1de60e802c

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_80.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondDerivativeHolomorphicSymm
import Theorems.hex_64.hex_78.Thm_GlobalTheory_analyticAt_of_eventually_differentiableAt_fin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution
    {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    (φ : E' → E) (b v w : E') (h : ∀ᶠ c in 𝓝 b, DifferentiableAt ℂ φ c) :
    fderiv ℂ (fun c => fderiv ℂ φ c v) b w = fderiv ℂ (fun c => fderiv ℂ φ c w) b v := by
  have hA : AnalyticAt ℂ φ b := analyticAt_of_eventually_differentiableAt_fin φ b h
  have hC : ContDiffAt ℂ ω φ b := hA.contDiffAt
  have hS : IsSymmSndFDerivAt ℂ φ b := hC.isSymmSndFDerivAt (by simp [minSmoothness])
  have hF : DifferentiableAt ℂ (fderiv ℂ φ) b :=
    (hC.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have key : ∀ u, fderiv ℂ (fun c => fderiv ℂ φ c u) b = (fderiv ℂ (fderiv ℂ φ) b).flip u := by
    intro u
    rw [fderiv_clm_apply hF (differentiableAt_const u)]
    ext x; simp
  rw [key v, key w]
  simp only [ContinuousLinearMap.flip_apply]
  exact hS w v
end GlobalTheory
