-- Prove2me | solution 1 for SumsDifferences.eq_mul_of_entropy_eq_of_pair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:16:04.002185+00:00
-- url     : https://prove2.me/submissions/e5efeec7-7e37-432b-8418-ee42630f8020

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality
public import Theorems.hex_78.hex_b4.Thm_SumsDifferences_eq_of_gibbs_eq
public import Theorems.hex_14.hex_af.Thm_SumsDifferences_sum_cross_entropy_marginals
public import Theorems.hex_61.hex_0b.Thm_SumsDifferences_pushWeight_nonneg
public import Theorems.hex_ae.hex_49.Thm_SumsDifferences_sum_pushWeight


set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α β γ : Type*}
variable [DecidableEq α] [DecidableEq β]
namespace SumsDifferences
theorem _root_.solution {K : Finset (α × β)} {P : α × β → ℝ}
    (hP : ∀ z ∈ K, 0 ≤ P z) (hsum : ∑ z ∈ K, P z = 1)
    (heq : entropy K P = pushEntropy K P Prod.fst + pushEntropy K P Prod.snd) :
    ∀ z ∈ K, pushWeight K P Prod.fst z.1 * pushWeight K P Prod.snd z.2 = P z := by
  classical
  set pf := pushWeight K P Prod.fst with hpf
  set pg := pushWeight K P Prod.snd with hpg
  have hpf0 : ∀ a, 0 ≤ pf a := fun a => pushWeight_nonneg hP a
  have hpg0 : ∀ b, 0 ≤ pg b := fun b => pushWeight_nonneg hP b
  have hdom1 : ∀ z ∈ K, P z ≤ pf z.1 := by
    intro z hz
    refine Finset.single_le_sum (f := P) (fun i hi => hP i (Finset.mem_filter.mp hi).1) ?_
    exact Finset.mem_filter.mpr ⟨hz, rfl⟩
  have hdom2 : ∀ z ∈ K, P z ≤ pg z.2 := by
    intro z hz
    refine Finset.single_le_sum (f := P) (fun i hi => hP i (Finset.mem_filter.mp hi).1) ?_
    exact Finset.mem_filter.mpr ⟨hz, rfl⟩
  have hKsub : K ⊆ (K.image Prod.fst) ×ˢ (K.image Prod.snd) := by
    intro z hz
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, Finset.mem_image_of_mem _ hz⟩
  have hqsum : ∑ z ∈ K, pf z.1 * pg z.2 ≤ ∑ z ∈ K, P z := by
    rw [hsum]
    calc ∑ z ∈ K, pf z.1 * pg z.2
        ≤ ∑ z ∈ (K.image Prod.fst) ×ˢ (K.image Prod.snd), pf z.1 * pg z.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hKsub
            (fun z _ _ => mul_nonneg (hpf0 _) (hpg0 _))
      _ = (∑ a ∈ K.image Prod.fst, pf a) * (∑ b ∈ K.image Prod.snd, pg b) := by
          rw [Finset.sum_product, ← Finset.sum_mul_sum]
      _ = 1 := by
          rw [hpf, hpg, sum_pushWeight, sum_pushWeight, hsum, mul_one]
  refine eq_of_gibbs_eq (s := K) (p := P) (q := fun z => pf z.1 * pg z.2)
    hP (fun z _ => mul_nonneg (hpf0 _) (hpg0 _))
    (fun z hz hpos => mul_pos (lt_of_lt_of_le hpos (hdom1 z hz))
      (lt_of_lt_of_le hpos (hdom2 z hz))) hqsum ?_
  rw [heq, ← sum_cross_entropy_marginals hP]
end SumsDifferences
