-- Prove2me | solution 1 for CxReadout.recovers_input
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T08:14:26.289642+00:00
-- url     : https://prove2.me/submissions/f7275c4c-7355-4466-a1f1-918abdef077d

import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators


namespace CxRetainedRead
open scoped BigOperators

variable {h : ℕ}
abbrev Mask (h : ℕ) := Finset (Fin h)

/-- Producer output indexed by a coordinate i. Each triple which omits i contributes once. -/
noncomputable def retained (ts : Finset (Mask h)) (x : Mask h → ℂ) (i : Fin h) : ℂ :=
  ∑ t ∈ ts, if i ∈ t then 0 else x t

/-- Read the retained totals in the all-E basis. -/
noncomputable def scatter (s : Mask h) (e : Fin h → ℂ) : ℂ :=
  (1 / ((h - 3 : ℕ) : ℂ)) * (∑ i, e i) - (1 / 2) * ∑ i ∈ s, e i

/-- The literal coefficients used in the replay of its C instruction. -/
theorem scatter_entries (s : Mask h) (e : Fin h → ℂ) :
    scatter s e = ∑ i, (1 / ((h - 3 : ℕ) : ℂ) - (if i ∈ s then 1 / 2 else 0)) * e i := by
  unfold scatter
  simp_rw [sub_mul]
  rw [Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  rw [Finset.mul_sum]
  have eqv (i : Fin h) : (if i ∈ s then (1 / 2 : ℂ) else 0) * e i =
      (if i ∈ s then (1 / 2 : ℂ) * e i else 0) := by split <;> simp_all
  simp_rw [eqv]
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Sum the producer outputs on an arbitrary set of rows by counting omitted coordinates. -/
theorem sum_retained (s : Mask h) (ts : Finset (Mask h)) (x : Mask h → ℂ) :
    (∑ i ∈ s, retained ts x i) = ∑ t ∈ ts, ((s \ t).card : ℂ) * x t := by
  unfold retained
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  calc
    (∑ i ∈ s, if i ∈ t then 0 else x t) =
        ∑ _i ∈ s.filter (fun i => i ∉ t), x t := by rw [Finset.sum_filter]; simp
    _ = _ := by rw [Finset.filter_notMem_eq_sdiff]; simp

/-- For triples in h coordinates each datum appears in exactly h-3 retained totals. -/
theorem retained_total (ts : Finset (Mask h)) (triples : ∀ t ∈ ts, t.card = 3)
    (x : Mask h → ℂ) :
    (∑ i, retained ts x i) = ((h - 3 : ℕ) : ℂ) * ∑ t ∈ ts, x t := by
  rw [sum_retained, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  change (tᶜ.card : ℂ) * x t = _
  rw [Finset.card_compl, Fintype.card_fin, triples t ht]

/-- Doubled effective coefficient at the original producer input. -/
def doubled (s t : Mask h) : ℤ := ((s ∩ t).card : ℤ) - 1
/-- A retained read on actual producer outputs has half-integer coefficients
at the input, in every dimension h > 3. -/
theorem scatter_on_producer (hh : 3 < h) (s : Mask h) (hs : s.card = 3)
    (ts : Finset (Mask h)) (triples : ∀ t ∈ ts, t.card = 3) (x : Mask h → ℂ) :
    scatter s (retained ts x) = ∑ t ∈ ts, ((doubled s t : ℤ) : ℂ) / 2 * x t := by
  have hpos : 0 < h - 3 := by omega
  have hn : ((h - 3 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hpos)
  unfold scatter
  rw [retained_total ts triples, one_div, ← mul_assoc, inv_mul_cancel₀ hn, one_mul,
    sum_retained, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have hc : ((s \ t).card : ℂ) + ((s ∩ t).card : ℂ) = 3 := by
    exact_mod_cast (Finset.card_sdiff_add_card_inter s t).trans hs
  unfold doubled
  push_cast
  linear_combination -(x t / 2) * hc

/-- Subtracting a read on the same dirty baseline cancels it, even when the
baseline is an arbitrary complex vector outside the producer image. -/
theorem dirty_read_difference (hh : 3 < h) (s : Mask h) (hs : s.card = 3)
    (ts : Finset (Mask h)) (triples : ∀ t ∈ ts, t.card = 3)
    (x : Mask h → ℂ) (dirty : Fin h → ℂ) :
    scatter s (fun i => dirty i + retained ts x i) - scatter s dirty =
      ∑ t ∈ ts, ((doubled s t : ℤ) : ℂ) / 2 * x t := by
  rw [← scatter_on_producer hh s hs ts triples]
  simp only [scatter, Finset.sum_add_distrib]
  ring

end CxRetainedRead

namespace CxReadout
open CxRetainedRead
variable {h : ℕ}

/-- The two piece types at a target triple in the round-eight addition DAG. -/
noncomputable def pieces (s : Mask h) (ts : Finset (Mask h)) (x : Mask h → ℂ) : ℂ :=
  (1/2 : ℂ) * (∑ t ∈ ts, if (s ∩ t).card = 0 then x t else 0) -
  (1/2 : ℂ) * (∑ t ∈ ts, if (s ∩ t).card = 2 then x t else 0)

private theorem coeff (s t : Mask h) (hs : s.card = 3) (ht : t.card = 3) (z : ℂ) :
    ((doubled s t : ℤ) : ℂ)/2 * z +
    ((1/2 : ℂ) * (if (s ∩ t).card = 0 then z else 0) -
     (1/2 : ℂ) * (if (s ∩ t).card = 2 then z else 0)) =
    if t = s then z else 0 := by
  have le := Finset.card_le_card (Finset.inter_subset_left (s₁ := s) (s₂ := t))
  have full : (s ∩ t).card = 3 ↔ t = s := by
    constructor
    · intro hc
      have left := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := s) (s₂ := t)) (by omega)
      have right := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := s) (s₂ := t)) (by omega)
      exact right.symm.trans left
    · rintro rfl
      simpa using hs
  by_cases eq : t = s
  · simp [doubled, eq, hs]
  · have ne := mt full.mp eq
    have possibilities : (s ∩ t).card = 0 ∨ (s ∩ t).card = 1 ∨ (s ∩ t).card = 2 := by omega
    rcases possibilities with hc | hc | hc <;> simp [doubled, hc, eq]
    ring

/-- The paired retained read plus the DAG's disjoint and intersection-two
corrections recovers an arbitrary complex input row on a common dirty baseline. -/
theorem checked_recovers_input (hh : 3 < h) (s : Mask h) (hs : s.card = 3)
    (ts : Finset (Mask h)) (triples : ∀ t ∈ ts, t.card = 3) (mem : s ∈ ts)
    (x : Mask h → ℂ) (dirty : Fin h → ℂ) :
    (scatter s (fun i => dirty i + retained ts x i) - scatter s dirty) + pieces s ts x = x s := by
  rw [dirty_read_difference hh s hs ts triples, pieces, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  calc
    _ = ∑ t ∈ ts, if t = s then x t else 0 := by
      apply Finset.sum_congr rfl
      intro t ht
      exact coeff s t hs (triples t ht) (x t)
    _ = x s := by simp [mem]

end CxReadout

theorem solution {h : ℕ}
    (hh : 3 < h) (s : Finset (Fin h)) (hs : s.card = 3)
    (ts : Finset (Finset (Fin h))) (triples : ∀ t ∈ ts, t.card = 3) (mem : s ∈ ts)
    (x : Finset (Fin h) → ℂ) (dirty : Fin h → ℂ) :
    let retained := fun i : Fin h => ∑ t ∈ ts, if i ∈ t then 0 else x t
    let scatter := fun e : Fin h → ℂ =>
      (1 / ((h - 3 : ℕ) : ℂ)) * (∑ i, e i) - (1 / 2) * ∑ i ∈ s, e i
    let pieces := (1 / 2 : ℂ) * (∑ t ∈ ts, if (s ∩ t).card = 0 then x t else 0) -
      (1 / 2 : ℂ) * (∑ t ∈ ts, if (s ∩ t).card = 2 then x t else 0)
    (scatter (fun i => dirty i + retained i) - scatter dirty) + pieces = x s := by
  exact CxReadout.checked_recovers_input hh s hs ts triples mem x dirty
