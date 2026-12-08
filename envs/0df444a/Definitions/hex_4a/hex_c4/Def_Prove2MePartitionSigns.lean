-- Prove2me | Definitions.hex_4a.hex_c4.Def_Prove2MePartitionSigns
-- name    : Prove2MePartitionSigns
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:51:02.472425+00:00
-- url     : https://prove2.me/theorems/4ac496e0-c023-5af3-9ba6-5497955a5502
-- title:
--   Gawron–Ulas nonperiodicity of restricted partition signs — definitions
-- statement:
--   Unordered partitions are represented by finite multiplicity functions over parts 3j+1. Weight is the sum of part values with multiplicity, length is the sum of multiplicities, and the signed count sums +1 and −1 for even and odd lengths respectively.
-- source:
--   Filip Gawron and Maciej Ulas, Sign behaviour of sums of weighted numbers of partitions, Conjecture 4.3, https://arxiv.org/pdf/2202.05221#page=11

import Mathlib

namespace Prove2MePartitionSigns

/-- Multiplicities of the parts `3 * j + 1`, with only finitely many nonzero. -/
abbrev Multiplicities := Π₀ _ : ℕ, ℕ

def weight (p : Multiplicities) : ℕ := ∑ j ∈ p.support, (3 * j + 1) * p j

def length (p : Multiplicities) : ℕ := ∑ j ∈ p.support, p j

/-- Unordered partitions of `n` into parts congruent to `1` modulo `3`. -/
abbrev RestrictedPartition (n : ℕ) := {p : Multiplicities // weight p = n}

private theorem le_weight {p : Multiplicities} {j : ℕ} (hj : j ∈ p.support) :
    (3 * j + 1) * p j ≤ weight p := by
  unfold weight
  exact Finset.single_le_sum (f := fun i ↦ (3 * i + 1) * p i) (fun _ _ ↦ Nat.zero_le _) hj

private theorem multiplicity_le_weight (p : Multiplicities) (j : ℕ) : p j ≤ weight p := by
  by_cases hj : j ∈ p.support
  · exact (Nat.le_mul_of_pos_left _ (by omega)).trans (le_weight hj)
  · simp [DFinsupp.notMem_support_iff.mp hj]

private theorem index_lt_weight {p : Multiplicities} {j : ℕ} (hj : j ∈ p.support) :
    j < weight p := by
  have hp : 0 < p j := Nat.pos_of_ne_zero (DFinsupp.mem_support_iff.mp hj)
  have h := (Nat.le_mul_of_pos_right (3 * j + 1) hp).trans (le_weight hj)
  omega

noncomputable instance (n : ℕ) : Fintype (RestrictedPartition n) := by
  let f (p : RestrictedPartition n) (j : Fin n) : Fin (n + 1) :=
    ⟨p.val j.val, by
      have h := multiplicity_le_weight p.val j.val
      rw [p.property] at h
      exact Nat.lt_succ_of_le h⟩
  refine Fintype.ofInjective f ?_
  intro p q hpq
  apply Subtype.ext
  ext j
  by_cases hj : j < n
  · exact congrArg Fin.val (congrFun hpq ⟨j, hj⟩)
  · have hp : j ∉ p.val.support := fun h ↦ hj (p.property ▸ index_lt_weight h)
    have hq : j ∉ q.val.support := fun h ↦ hj (q.property ▸ index_lt_weight h)
    rw [DFinsupp.notMem_support_iff.mp hp, DFinsupp.notMem_support_iff.mp hq]

/-- The number with even length minus the number with odd length. -/
noncomputable def signedCount (n : ℕ) : ℤ :=
  ∑ p : RestrictedPartition n, (-1) ^ length p.val

end Prove2MePartitionSigns


