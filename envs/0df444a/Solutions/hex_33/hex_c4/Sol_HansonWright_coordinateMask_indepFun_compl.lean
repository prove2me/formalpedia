-- Prove2me | solution 1 for HansonWright.coordinateMask_indepFun_compl
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:39:20.136003+00:00
-- url     : https://prove2.me/submissions/738ab9e7-f55b-4272-8b77-bf07ea79a96d

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_74.hex_f8.Thm_HansonWright_measurable_subtypeMask
attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (h_indep : iIndepFun X μ) (hX_meas : ∀ i, AEMeasurable (X i) μ)
    (s : Finset (Fin n)) :
    (fun ω => coordinateMask ((Finset.univ : Finset (Fin n)) \ s) (randomVector X ω))
      ⟂ᵢ[μ]
    (fun ω => coordinateMask s (randomVector X ω)) := by
  classical
  let t : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ s
  have hdisj : Disjoint t s := by
    dsimp [t]
    exact Finset.sdiff_disjoint
  have hblocks :
      (fun ω (i : t) => X i ω) ⟂ᵢ[μ] (fun ω (i : s) => X i ω) :=
    h_indep.indepFun_finset₀ t s hdisj hX_meas
  have hcomp :
      ((subtypeMask t) ∘ fun ω (i : t) => X i ω) ⟂ᵢ[μ]
        ((subtypeMask s) ∘ fun ω (i : s) => X i ω) :=
    hblocks.comp (measurable_subtypeMask t) (measurable_subtypeMask s)
  refine hcomp.congr ?_ ?_
  · filter_upwards with ω
    ext i
    by_cases hi : i ∈ t
    · simp [t, coordinateMask, subtypeMask]
    · simp [t, coordinateMask, subtypeMask]
  · filter_upwards with ω
    ext i
    by_cases hi : i ∈ s
    · simp [coordinateMask, subtypeMask, hi]
    · simp [coordinateMask, subtypeMask, hi]
end HansonWright
