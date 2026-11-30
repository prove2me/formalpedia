-- Prove2me | solution 1 for SumsDifferences.NonShannon.copy_sum_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:30:01.137174+00:00
-- url     : https://prove2.me/submissions/ac4fbec8-b34a-41cd-bdad-906e0f7bf974

module
public import Mathlib
public import Definitions.hex_98.hex_1a.Def_SumDifference_CondEntropy
public import Definitions.hex_65.hex_18.Def_SumDifference_CopyLemma
public import Theorems.hex_26.hex_61.Thm_SumsDifferences_NonShannon_pushWeight_pos_of_pos
public import Theorems.hex_26.hex_ba.Thm_SumsDifferences_NonShannon_pushWeight_eq_sum_ite

set_option autoImplicit true
@[expose] public section
public section
open Finset
open SumsDifferences
open SumsDifferences.NonShannon
variable {ι κ α β : Type*} [DecidableEq κ]
namespace SumsDifferences.NonShannon
theorem _root_.solution {s : Finset ι} {p : ι → ℝ} (hp : ∀ i ∈ s, 0 ≤ p i) (K : ι → κ)
    (φ : ι → ℝ) :
    ∑ q ∈ copySet s K, copyW s p K q * φ q.1 = ∑ i ∈ s, p i * φ i := by
  classical
  have h1 : ∑ q ∈ copySet s K, copyW s p K q * φ q.1
      = ∑ i ∈ s, ∑ j ∈ s, (if K i = K j then copyW s p K (i, j) * φ i else 0) := by
    rw [copySet, Finset.sum_filter, Finset.sum_product]
  rw [h1]
  refine Finset.sum_congr rfl fun i hi => ?_
  rcases (hp i hi).lt_or_eq with hpi | hpi
  · have hc := pushWeight_pos_of_pos hp K hi hpi
    have hsum : ∑ j ∈ s, (if K i = K j then copyW s p K (i, j) * φ i else 0)
        = p i * φ i / pushWeight s p K (K i) * ∑ j ∈ s, p j * (if K j = K i then 1 else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h : K i = K j
      · rw [if_pos h, if_pos h.symm]; simp only [copyW]; field_simp
      · rw [if_neg h, if_neg (Ne.symm h)]; ring
    rw [hsum, ← pushWeight_eq_sum_ite]
    field_simp
  · rw [← hpi]
    simp only [copyW, zero_mul]
    exact Finset.sum_eq_zero fun j _ => by rw [← hpi]; simp
end SumsDifferences.NonShannon
