-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc.diff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:14:40.04879+00:00
-- url     : https://prove2.me/submissions/557f9267-61b7-4d66-b881-21c3addc0b2e

import Mathlib
import Definitions.hex_3a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HasStepCharts
import Definitions.hex_8e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SelM
import Definitions.hex_94.hex_71.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsClosedSectionBoundary
import Definitions.hex_f3.hex_95.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LinearIndependentMulSelM
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramMatrixSubScalarPosSemidefStatement
import Definitions.hex_0f.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagGapHolomorphicPullbackFourth
import Theorems.hex_a3.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_PB_IsBlockDiag_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepW GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
namespace GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
theorem _root_.solution : ∀ (n k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (G : E → Matrix (Fin n) (Fin n) ℂ) (V : E → Matrix (Fin n) (Fin k) ℂ) (x : E), (∀ p q, DifferentiableAt ℝ (fun y => G y p q) x) → (∀ p q, DifferentiableAt ℝ (fun y => V y p q) x) → ((V x)ᴴ * G x * V x).det.re ≠ 0 → DifferentiableAt ℝ (fun y => Real.log ((V y)ᴴ * G y * V y).det.re) x := by
  intro n k E _ _ G V x hG hV hne
  have hVc : ∀ p q, DifferentiableAt ℝ (fun y => star (V y p q)) x := fun p q =>
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt.comp x (hV p q)
  have hM : ∀ a c, DifferentiableAt ℝ (fun y => ((V y)ᴴ * G y * V y) a c) x := by
    intro a c
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine DifferentiableAt.fun_sum fun d _ => DifferentiableAt.mul (DifferentiableAt.fun_sum fun f _ => ?_) (hV d c)
    exact (hVc f a).mul (hG f d)
  have hprod : ∀ (s : Finset (Fin k)) (σ : Equiv.Perm (Fin k)),
      DifferentiableAt ℝ (fun y => ∏ i ∈ s, ((V y)ᴴ * G y * V y) (σ i) i) x := by
    intro s σ
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.prod_insert ha]
      exact (hM _ _).mul ih
  have hdet : DifferentiableAt ℝ (fun y => ((V y)ᴴ * G y * V y).det) x := by
    simp only [Matrix.det_apply]
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_smul ?_ _
    exact hprod Finset.univ σ
  exact (Complex.reCLM.differentiableAt.comp x hdet).log hne
end GlobalTheory.CompanionTheory.Ar.PB.StepW.GradLoc
