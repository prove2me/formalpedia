-- Prove2me | solution 1 for SumsDifferences.sum_cross_entropy_marginals
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:01:11.575955+00:00
-- url     : https://prove2.me/submissions/7151dd19-7b49-4a9d-993c-ae6514ba15bf

module
public import Mathlib
public import Definitions.hex_e4.hex_7c.Def_SumDifference_FinEntropy
public import Definitions.hex_c8.hex_cc.Def_SumDifference_JointEntropy
public import Definitions.hex_10.hex_79.Def_SumDifference_EntropyEquality

set_option autoImplicit true
@[expose] public section
public section
open Finset Real
open SumsDifferences
variable {ι α β γ : Type*}
variable [DecidableEq α] [DecidableEq β]
namespace SumsDifferences
theorem _root_.solution {K : Finset (α × β)} {P : α × β → ℝ}
    (hP : ∀ z ∈ K, 0 ≤ P z) :
    ∑ z ∈ K, -(P z *
        Real.log (pushWeight K P Prod.fst z.1 * pushWeight K P Prod.snd z.2))
      = pushEntropy K P Prod.fst + pushEntropy K P Prod.snd := by
  classical
  set pf := pushWeight K P Prod.fst with hpf
  set pg := pushWeight K P Prod.snd with hpg
  have hdom1 : ∀ z ∈ K, P z ≤ pf z.1 := by
    intro z hz
    refine Finset.single_le_sum (f := P) (fun i hi => hP i (Finset.mem_filter.mp hi).1) ?_
    exact Finset.mem_filter.mpr ⟨hz, rfl⟩
  have hdom2 : ∀ z ∈ K, P z ≤ pg z.2 := by
    intro z hz
    refine Finset.single_le_sum (f := P) (fun i hi => hP i (Finset.mem_filter.mp hi).1) ?_
    exact Finset.mem_filter.mpr ⟨hz, rfl⟩
  have hsplit : ∀ z ∈ K, -(P z * Real.log (pf z.1 * pg z.2))
      = -(P z * Real.log (pf z.1)) + -(P z * Real.log (pg z.2)) := by
    intro z hz
    rcases eq_or_lt_of_le (hP z hz) with h | h
    · simp [← h]
    · rw [Real.log_mul (ne_of_gt (lt_of_lt_of_le h (hdom1 z hz)))
        (ne_of_gt (lt_of_lt_of_le h (hdom2 z hz)))]
      ring
  have hm1 : ∑ z ∈ K, -(P z * Real.log (pf z.1)) = pushEntropy K P Prod.fst := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun z : α × β => z.1) (t := K.image Prod.fst)
      (fun z hz => Finset.mem_image_of_mem _ hz)
      (fun z => -(P z * Real.log (pf z.1)))]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hc : ∀ z ∈ K.filter (fun z : α × β => z.1 = a),
        -(P z * Real.log (pf z.1)) = -(P z * Real.log (pf a)) := by
      intro z hz; rw [(Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hc]
    have hfac : ∑ z ∈ K.filter (fun z : α × β => z.1 = a), -(P z * Real.log (pf a))
        = -((∑ z ∈ K.filter (fun z : α × β => z.1 = a), P z) * Real.log (pf a)) := by
      rw [Finset.sum_mul]; simp
    rw [hfac]
    simp [Real.negMulLog, hpf, pushWeight]
  have hm2 : ∑ z ∈ K, -(P z * Real.log (pg z.2)) = pushEntropy K P Prod.snd := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun z : α × β => z.2) (t := K.image Prod.snd)
      (fun z hz => Finset.mem_image_of_mem _ hz)
      (fun z => -(P z * Real.log (pg z.2)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hc : ∀ z ∈ K.filter (fun z : α × β => z.2 = b),
        -(P z * Real.log (pg z.2)) = -(P z * Real.log (pg b)) := by
      intro z hz; rw [(Finset.mem_filter.mp hz).2]
    rw [Finset.sum_congr rfl hc]
    have hfac : ∑ z ∈ K.filter (fun z : α × β => z.2 = b), -(P z * Real.log (pg b))
        = -((∑ z ∈ K.filter (fun z : α × β => z.2 = b), P z) * Real.log (pg b)) := by
      rw [Finset.sum_mul]; simp
    rw [hfac]
    simp [Real.negMulLog, hpg, pushWeight]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hm1, hm2]
end SumsDifferences
