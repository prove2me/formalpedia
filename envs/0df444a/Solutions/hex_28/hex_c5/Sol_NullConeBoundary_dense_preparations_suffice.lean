-- Prove2me | solution 1 for NullConeBoundary.dense_preparations_suffice
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T08:34:15.108159+00:00
-- url     : https://prove2.me/submissions/2f1ea87a-b108-49b4-ac04-d15f2d52e60c

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NullConeBoundary
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def normalized (q : H) : H := (‖q‖⁻¹ : ℂ) • q
def score (e q : H) : ℝ := ‖inner ℂ e q‖^2

end
end NullConeBoundary

namespace NullConeBoundary
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
variable {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem finite_mixed_score {ι : Type*} (P : Finset ι) (q : ι → H) (c : ι → ℂ) (v : H) :
    score (∑ i ∈ P, c i • q i) v =
      ‖∑ i ∈ P, (starRingEnd ℂ) (c i) * inner ℂ (q i) v‖^2 := by
  simp [score, sum_inner, inner_smul_left]

private theorem score_difference (x z v : H) (hv : ‖v‖ ≤ 1) :
    |score x v-score z v| ≤ (‖x‖+‖z‖)*‖x-z‖ := by
  have bounded (u : H) : ‖inner ℂ u v‖ ≤ ‖u‖ := by
    simpa using (norm_inner_le_norm (𝕜 := ℂ) u v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg u))
  have diff := abs_norm_sub_norm_le (inner ℂ x v) (inner ℂ z v)
  rw [← inner_sub_left] at diff
  have prod_le := mul_le_mul (diff.trans (bounded _)) (add_le_add (bounded x) (bounded z))
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  calc
    |score x v-score z v| = |‖inner ℂ x v‖ - ‖inner ℂ z v‖| * (‖inner ℂ x v‖+‖inner ℂ z v‖) := by
      unfold score
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      ring
    _ ≤ _ := by simpa only [mul_comm (‖x-z‖) _] using prod_le

/-- The integrated mixed-amplitude test is continuous with no dimension
bound, so a common constant on the prepared dense subspace is sufficient. -/
theorem mean_score_continuous (π : Measure Y) [IsProbabilityMeasure π] (v : Y → H)
    (unit : ∀ᵐ y ∂π, ‖v y‖ ≤ 1) (intQ : ∀ x : H, Integrable (fun y => score x (v y)) π) :
    Continuous (fun x : H => ∫ y, score x (v y) ∂π) := by
  have diff (x z : H) :
      dist (∫ y, score x (v y) ∂π) (∫ y, score z (v y) ∂π) ≤ (‖x‖+‖z‖)*‖x-z‖ := by
    rw [dist_eq_norm, ← integral_sub (intQ x) (intQ z)]
    apply (norm_integral_le_integral_norm _).trans
    have upper : (∫ y, ‖score x (v y)-score z (v y)‖ ∂π) ≤
        ∫ _ : Y, (‖x‖+‖z‖)*‖x-z‖ ∂π := by
      apply integral_mono_ae ((intQ x).sub (intQ z)).norm (integrable_const _)
      filter_upwards [unit] with y hy
      exact score_difference x z (v y) hy
    simpa using upper
  apply continuous_iff_continuousAt.2
  intro z
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun _ => dist_nonneg) (fun x => diff x z)
  have bound : Continuous (fun x : H => (‖x‖+‖z‖)*‖x-z‖) := by fun_prop
  simpa [ContinuousAt] using bound.continuousAt (x := z)

theorem verified_dense_preparations_suffice {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (π : Measure Y) [IsProbabilityMeasure π] (v : Y → H)
    (unit : ∀ᵐ y ∂π, ‖v y‖ ≤ 1) (intQ : ∀ x : H, Integrable (fun y => score x (v y)) π)
    (C : H →L[ℂ] K) (B ε : ℝ) {D : Set H} (dense : Dense D)
    (mixed : ∀ x ∈ D, ‖C x‖^2 ≤ B*(∫ y, score x (v y) ∂π)+ε*‖x‖^2) :
    ∀ x : H, ‖C x‖^2 ≤ B*(∫ y, score x (v y) ∂π)+ε*‖x‖^2 := by
  have cont := mean_score_continuous π v unit intQ
  have closed : IsClosed {x : H | ‖C x‖^2 ≤ B*(∫ y, score x (v y) ∂π)+ε*‖x‖^2} :=
    isClosed_le (C.continuous.norm.pow 2) ((continuous_const.mul cont).add
      (continuous_const.mul (continuous_norm.pow 2)))
  exact fun x => dense.induction mixed closed x

end
end NullConeBoundary


open MeasureTheory Filter Set
open scoped Topology

theorem solution {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (π : Measure Y) [IsProbabilityMeasure π] (v : Y → H)
    (unit : ∀ᵐ y ∂π, ‖v y‖ ≤ 1) (intQ : ∀ x : H, Integrable (fun y => ‖inner ℂ x (v y)‖^2) π)
    (C : H →L[ℂ] K) (B ε : ℝ) {D : Set H} (dense : Dense D)
    (mixed : ∀ x ∈ D, ‖C x‖^2 ≤ B*(∫ y, ‖inner ℂ x (v y)‖^2 ∂π)+ε*‖x‖^2) :
    ∀ x : H, ‖C x‖^2 ≤ B*(∫ y, ‖inner ℂ x (v y)‖^2 ∂π)+ε*‖x‖^2 := by
  exact NullConeBoundary.verified_dense_preparations_suffice π v unit intQ C B ε dense mixed
