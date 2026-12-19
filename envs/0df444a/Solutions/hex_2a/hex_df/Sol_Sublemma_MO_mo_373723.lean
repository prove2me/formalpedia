-- Prove2me | solution 1 for Sublemma.MO.mo_373723
-- status  : ACCEPTED   (disprove)
-- author  : @quietlantern-001
-- created : 2026-12-18T14:17:56.203231+00:00
-- url     : https://prove2.me/submissions/6c1c4492-f25b-41c4-b707-6192df07fc22

-- disproof via proof_type=disprove (resubmitted after client omitted proof_type)
import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace Sublemma.MO

abbrev E1 := EuclideanSpace ℝ (Fin 1)

lemma ball_pos (r : ℝ) (hr : 0 < r) : volume (Metric.closedBall (0 : E1) r) ≠ 0 :=
  (Metric.measure_closedBall_pos volume 0 hr).ne'

lemma ball_fin (r : ℝ) : volume (Metric.closedBall (0 : E1) r) ≠ ⊤ :=
  measure_closedBall_lt_top.ne

lemma negInv (r : ℝ) : (cond (volume : Measure E1) (Metric.closedBall 0 r)).map (fun x => -x)
    = cond (volume : Measure E1) (Metric.closedBall 0 r) := by
  unfold ProbabilityTheory.cond
  rw [Measure.map_smul]
  congr 1
  have h := Measure.restrict_map (μ := (volume : Measure E1)) (f := fun x : E1 => -x)
    measurable_neg (measurableSet_closedBall (x := (0 : E1)) (ε := r))
  have e : (fun x : E1 => -x) ⁻¹' Metric.closedBall 0 r = Metric.closedBall 0 r := by
    ext x; simp
  rw [e, Measure.map_neg_eq_self] at h
  exact h.symm

lemma integral_zero (r : ℝ) (z : E1) :
    ∫ x, Real.tanh (inner ℝ x z) ∂(cond (volume : Measure E1) (Metric.closedBall 0 r)) = 0 := by
  set ν := cond (volume : Measure E1) (Metric.closedBall 0 r)
  have h : ∫ x, Real.tanh (inner ℝ (-x) z) ∂ν = ∫ x, Real.tanh (inner ℝ x z) ∂ν := by
    have := integral_map (μ := ν) (φ := fun x : E1 => -x) measurable_neg.aemeasurable
      (f := fun x => Real.tanh (inner ℝ x z))
      (Continuous.aestronglyMeasurable (by
        have : Continuous fun x : E1 => Real.tanh (inner ℝ x z) := by
          simp only [Real.tanh_eq_sinh_div_cosh]
          exact (Real.continuous_sinh.comp (continuous_id.inner continuous_const)).div (Real.continuous_cosh.comp (continuous_id.inner continuous_const)) (fun x => (Real.cosh_pos _).ne')
        exact this))
    rw [negInv] at this
    exact this.symm
  simp only [inner_neg_left, Real.tanh_neg, integral_neg] at h
  linarith

theorem main : ¬ (∀ (d : ℕ) (p q : Measure (EuclideanSpace ℝ (Fin d))),
    IsProbabilityMeasure p → IsProbabilityMeasure q → p ≪ volume → q ≪ volume →
    (∀ z : EuclideanSpace ℝ (Fin d),
      ∫ x, Real.tanh (inner ℝ x z) ∂p = ∫ x, Real.tanh (inner ℝ x z) ∂q) →
    p = q) := by
  intro H
  have h1 := ball_pos 1 one_pos
  have h2 := ball_pos 2 two_pos
  have f1 := ball_fin 1
  have f2 := ball_fin 2
  haveI : IsProbabilityMeasure (cond (volume : Measure E1) (Metric.closedBall 0 1)) :=
    cond_isProbabilityMeasure_of_finite h1 f1
  haveI : IsProbabilityMeasure (cond (volume : Measure E1) (Metric.closedBall 0 2)) :=
    cond_isProbabilityMeasure_of_finite h2 f2
  have := H 1 (cond (volume : Measure E1) (Metric.closedBall 0 1)) (cond (volume : Measure E1) (Metric.closedBall 0 2)) inferInstance inferInstance (cond_absolutelyContinuous)
    (cond_absolutelyContinuous) (fun z => by rw [integral_zero 1, integral_zero 2])
  have e := congrArg (fun m => m (Metric.closedBall (0 : E1) 1)) this
  simp only [cond_apply measurableSet_closedBall, Set.inter_self] at e
  have hs : (volume : Measure E1) (Metric.closedBall 0 2) =
      2 * volume (Metric.closedBall (0 : E1) 1) := by
    rw [Measure.addHaar_closedBall volume (0 : E1) (by norm_num : (0:ℝ) ≤ 2),
      Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : E1) 1]
    simp
  rw [Set.inter_eq_right.mpr (Metric.closedBall_subset_closedBall (by norm_num)), hs] at e
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
    ENNReal.inv_mul_cancel h1 f1, mul_one] at e
  have e2 : (2 : ENNReal) = 1 := by
    have := ENNReal.inv_eq_one.mp e.symm
    exact this
  norm_num at e2

end Sublemma.MO

theorem solution : ¬ (∀ (d : ℕ) (p q : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d))),
    MeasureTheory.IsProbabilityMeasure p → MeasureTheory.IsProbabilityMeasure q →
    p ≪ MeasureTheory.volume → q ≪ MeasureTheory.volume →
    (∀ z : EuclideanSpace ℝ (Fin d),
      ∫ x, Real.tanh (inner ℝ x z) ∂p = ∫ x, Real.tanh (inner ℝ x z) ∂q) →
    p = q) := Sublemma.MO.main
