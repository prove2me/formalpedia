-- Prove2me | solution 1 for HollandLeinhardt.integral_H_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:35:19.605565+00:00
-- url     : https://prove2.me/submissions/af3ad50f-007b-4fdc-99fa-8e071ba7b906

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem

section
open Finset MeasureTheory ProbabilityTheory

namespace HollandLeinhardt

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)

section Indicators

variable {μ k cls}
variable (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
include hcls

omit hcls [MeasurableSpace Ω] in
lemma H_eq_sum (u : ι) :
    H k cls u = fun ω => ∑ K ∈ subsets V k, {ω | cls ω K = u}.indicator (1 : Ω → ℝ) ω := by
  classical
  ext ω
  simp only [H, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  rw [Finset.sum_boole]

lemma integral_H [IsProbabilityMeasure μ] (u : ι) :
    μ[H k cls u] = ∑ K ∈ subsets V k, P μ cls K u := by
  rw [H_eq_sum, integral_finsetSum _ fun K _ =>
    ((integrable_const 1).indicator (hcls K u))]
  refine sum_congr rfl fun K _ => ?_
  rw [integral_indicator_one (hcls K u)]; rfl

end Indicators

/-- Multiplying an average back by its denominator recovers the sum, also when there are no
terms (then the denominator and the sum both vanish). -/
lemma choose_mul_pbar (u : ι) :
    ((Fintype.card V).choose k : ℝ) * pbar μ k cls u = ∑ K ∈ subsets V k, P μ cls K u := by
  unfold pbar
  rcases eq_or_ne ((Fintype.card V).choose k : ℝ) 0 with h | h
  · have : subsets V k = ∅ := by
      rw [← card_eq_zero, card_powersetCard, card_univ]; exact_mod_cast h
    rw [this, sum_empty, h, zero_mul]
  · exact mul_div_cancel₀ _ h

end HollandLeinhardt
end

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
theorem solution [IsProbabilityMeasure μ] (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u})
    (u : ι) : μ[H k cls u] = (Fintype.card V).choose k * pbar μ k cls u := by
  rw [integral_H hcls, choose_mul_pbar]
