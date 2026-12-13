-- Prove2me | solution 1 for MindUploadingTheory.exponential_memory_realization
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T02:09:59.966348+00:00
-- url     : https://prove2.me/submissions/a7a91c7b-c55b-4688-9eb2-a4fb01303296

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_3c.hex_47.Def_MUT_MemoryKernels
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

open MeasureTheory MindUploadingTheory

private theorem memory_dynamics_cert (beta b : ℝ) (u : ℝ → ℝ) (hu : Continuous u) :
    expMemoryState beta b u 0 = 0 ∧
    ∀ t : ℝ, HasDerivAt (expMemoryState beta b u)
      (-beta * expMemoryState beta b u t + b * u t) t := by
  constructor
  · simp [expMemoryState]
  · intro t
    let g (s : ℝ) := Real.exp (beta*s) * b * u s
    let I (s : ℝ) := ∫ y in (0 : ℝ)..s, g y
    have hg : Continuous g :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const).mul hu
    have hI : HasDerivAt I (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
        hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
    have heq : expMemoryState beta b u = fun s => Real.exp (-beta*s) * I s := by
      funext s
      unfold expMemoryState
      change (∫ y in (0 : ℝ)..s, Real.exp (-beta*(s-y)) * b * u y) =
        Real.exp (-beta*s) * (∫ y in (0 : ℝ)..s, g y)
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [g]
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
      congr 3
      ring
    rw [heq]
    have hExp := (((hasDerivAt_id t).const_mul (-beta)).exp)
    convert hExp.mul hI using 1 <;> try rfl
    simp only [id_eq, mul_one, g]
    have hcancel : Real.exp (-beta*t) * Real.exp (beta*t) = 1 := by
      rw [← Real.exp_add, show -beta*t + beta*t = 0 by ring, Real.exp_zero]
    calc
      _ = -beta * (Real.exp (-beta*t) * I t) +
          (Real.exp (-beta*t) * Real.exp (beta*t)) * (b * u t) := by rw [hcancel, one_mul]
      _ = _ := by ring


open Set Metric
open scoped NNReal BigOperators

set_option linter.unusedVariables false in
theorem solution (m : ℕ) (a b beta : Fin m → ℝ)
    (hbeta : ∀ j, 0 < beta j) (u : ℝ → ℝ) (hu : Continuous u) :
    (∀ t : ℝ, 0 ≤ t →
      memoryConvolution (expMemoryKernel a b beta) u t =
        ∑ j, a j * expMemoryState (beta j) (b j) u t) ∧
    (∀ q : Fin m → ℝ → ℝ,
      (∀ j, q j 0 = 0) →
      (∀ j t, 0 ≤ t → HasDerivAt (q j) (-beta j * q j t + b j * u t) t) →
      ∀ j t, 0 ≤ t → q j t = expMemoryState (beta j) (b j) u t) := by
  constructor
  · intro t _
    unfold memoryConvolution expMemoryKernel expMemoryState
    simp_rw [Finset.sum_mul]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j _
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      ring
    · intro j _
      apply Continuous.intervalIntegrable
      have he : Continuous (fun s : ℝ => Real.exp (-beta j * (t-s))) :=
        Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      exact (((continuous_const.mul he).mul continuous_const).mul hu)
  · intro q hq0 hqd j t ht
    let f := expMemoryState (beta j) (b j) u
    obtain ⟨hf0, hfd⟩ := memory_dynamics_cert (beta j) (b j) u hu
    let v (s x : ℝ) := -beta j * x + b j * u s
    let K : ℝ≥0 := ⟨|beta j|, abs_nonneg _⟩
    have hLip (s : ℝ) : LipschitzWith K (v s) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      rw [Real.dist_eq, Real.dist_eq]
      have he : v s x - v s y = -(beta j) * (x-y) := by unfold v; ring
      rw [he, abs_mul, abs_neg]
      exact le_rfl
    have hcq : ContinuousOn (q j) (Set.Icc 0 t) :=
      HasDerivAt.continuousOn (fun s hs => hqd j s hs.1)
    have hcf : ContinuousOn f (Set.Icc 0 t) :=
      HasDerivAt.continuousOn (fun s _ => hfd s)
    have h := ODE_solution_unique (v := v) (a := 0) (b := t) hLip
      hcq (fun s hs => (hqd j s hs.1).hasDerivWithinAt)
      hcf (fun s _ => (hfd s).hasDerivWithinAt) ((hq0 j).trans hf0.symm)
    exact h ⟨ht, le_rfl⟩
