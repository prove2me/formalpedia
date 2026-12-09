-- Prove2me | solution 1 for Noba2021.Bridges.poissonCountFirstMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:16:39.181296+00:00
-- url     : https://prove2.me/submissions/4dd11942-3648-49e6-af3e-8ca93da6ee11

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (r : ℝ≥0) :
    Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) ∧
      (∫ n : ℕ, (n:ℝ) ∂poissonMeasure r)=(r:ℝ) := by
  let R : ℝ := r
  let f (n : ℕ) := Real.exp (-R)*R^n/(n.factorial:ℝ)*(n:ℝ)
  let g (n : ℕ) := R^n/(n.factorial:ℝ)
  have hg : HasSum g (Real.exp R) := by
    simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp R
  have he (n : ℕ) : f (n+1)=Real.exp (-R)*R*g n := by
    unfold f g
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    have H : (n:ℝ)+1 ≠0 := by positivity
    have hF : (n.factorial:ℝ)≠0 := by positivity
    field_simp [H,hF] <;> ring
  have hf : HasSum f ((Real.exp (-R)*R)*Real.exp R) := by
    apply (hasSum_nat_add_iff' 1).1
    rw [show (∑ i ∈ Finset.range 1, f i)=0 by simp [f],sub_zero]
    simpa only [he] using hg.mul_left (Real.exp (-R)*R)
  have hI : Integrable (fun n : ℕ => (n:ℝ)) (poissonMeasure r) := by
    apply integrable_poissonMeasure_iff.mpr
    simpa only [Real.norm_natCast,f,R] using hf.summable
  refine ⟨hI,?_⟩
  rw [integral_poissonMeasure]
  change (∑' n, f n)=R
  rw [hf.tsum_eq,mul_comm (Real.exp (-R)) R,mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]
