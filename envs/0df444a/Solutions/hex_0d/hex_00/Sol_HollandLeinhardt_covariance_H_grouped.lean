-- Prove2me | solution 1 for HollandLeinhardt.covariance_H_grouped
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:37:09.234407+00:00
-- url     : https://prove2.me/submissions/30b70868-9939-4ce6-8e10-d54895814ec1

import Mathlib
import Definitions.hex_ff.hex_a3.Def_HL_Theorem
import Theorems.hex_30.hex_14.Thm_HollandLeinhardt_integral_H_eq
import Theorems.hex_c6.hex_7b.Thm_HollandLeinhardt_sum_pairs_eq_sum_overlap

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

lemma memLp_H [IsProbabilityMeasure μ] (u : ι) (p : ENNReal) : MemLp (H k cls u) p μ := by
  rw [H_eq_sum]
  exact memLp_finsetSum _ fun K _ => (memLp_const 1).indicator (hcls K u)

lemma integral_H_mul_H [IsProbabilityMeasure μ] (u v : ι) :
    μ[H k cls u * H k cls v] =
      ∑ p ∈ subsets V k ×ˢ subsets V k, P2 μ cls p.1 p.2 u v := by
  have : H k cls u * H k cls v = fun ω => ∑ p ∈ subsets V k ×ˢ subsets V k,
      ({ω | cls ω p.1 = u} ∩ {ω | cls ω p.2 = v}).indicator (1 : Ω → ℝ) ω := by
    ext ω
    simp only [H_eq_sum, Pi.mul_apply, sum_mul_sum, Set.inter_indicator_one]
    rw [← sum_product']
  rw [this, integral_finsetSum _ fun p _ =>
    (integrable_const 1).indicator ((hcls _ u).inter (hcls _ v))]
  refine sum_congr rfl fun p _ => ?_
  rw [integral_indicator_one ((hcls _ u).inter (hcls _ v))]
  rfl

end Indicators

end HollandLeinhardt
end

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {ι : Type*} (k : ℕ) (cls : Ω → Finset V → ι)
theorem solution [IsProbabilityMeasure μ]
    (hcls : ∀ K u, MeasurableSet {ω | cls ω K = u}) (u v : ι) :
    cov[H k cls u, H k cls v; μ] =
      ∑ j ∈ range (k + 1), ((Fintype.card V).choose k * (Fintype.card V - k).choose (k - j) *
        k.choose j : ℝ) * pbarj μ k cls j u v -
      ((Fintype.card V).choose k * pbar μ k cls u) *
        ((Fintype.card V).choose k * pbar μ k cls v) := by
  rw [covariance_eq_sub (memLp_H hcls u 2) (memLp_H hcls v 2), integral_H_mul_H hcls,
    integral_H_eq μ k cls hcls, integral_H_eq μ k cls hcls, sum_pairs_eq_sum_overlap]
