-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_value_of_time_recycling
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:46:43.567085+00:00
-- url     : https://prove2.me/submissions/42faf427-8891-4723-8794-3830f9796724

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_28.hex_22.Thm_CarbonPricingTraffic_section_7_value_of_time_sorting

open CarbonPricingTraffic in
theorem solution {I R : Type} [Fintype I] [Fintype R] [Nonempty R]
    (d : I → ℝ) (hd : ∀ i, 0 < d i) (α : I → ℝ) (hα : ∀ i, 0 < α i) (e : R → ℝ) :
    let N : Inst := { I := I, P := fun _ => R, d := d, d_pos := hd }
    ∀ (T : N.Flow → R → ℝ) (lam : ℝ), 0 < lam →
      ∀ x ∈ N.WE1 (fun x ip => T x ip.2) (fun ip => e ip.2 / α ip.1) lam,
      (∀ k : I, (∀ j : I, j ≠ k → α k < α j) →
        lam * ∑ s : R, e s * x ⟨k, s⟩ ≤
          d k / (∑ j : I, d j) * (lam * ∑ j : I, ∑ r : R, e r * x ⟨j, r⟩)) ∧
      (∀ i : I, (∀ j : I, j ≠ i → α j < α i) →
        d i / (∑ j : I, d j) * (lam * ∑ j : I, ∑ r : R, e r * x ⟨j, r⟩) ≤
          lam * ∑ r : R, e r * x ⟨i, r⟩) := by
  intro N T lam hlam x hx
  have hD : ∀ j : I, 0 < ∑ j : I, d j := fun j =>
    Finset.sum_pos (fun j _ => hd j) ⟨j, Finset.mem_univ j⟩
  have sort := fun i k hik =>
    (section_7_value_of_time_sorting d hd α hα e T lam hlam x hx i k hik).2
  constructor
  · intro k hk
    have key : (∑ j : I, d j) * ∑ s : R, e s * x ⟨k, s⟩ ≤
        d k * ∑ j : I, ∑ r : R, e r * x ⟨j, r⟩ := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = k
      · subst hj; exact le_rfl
      · exact sort j k (hk j hj)
    rw [div_mul_eq_mul_div, le_div_iff₀ (hD k)]
    nlinarith
  · intro i hi
    have key : d i * ∑ j : I, ∑ r : R, e r * x ⟨j, r⟩ ≤
        (∑ j : I, d j) * ∑ r : R, e r * x ⟨i, r⟩ := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · subst hj; exact le_rfl
      · exact sort i j (hi j hj)
    rw [div_mul_eq_mul_div, div_le_iff₀ (hD i)]
    nlinarith
