-- Prove2me | solution 1 for PvsNP.SparseMonomialProbes.eq_of_small_probe_agreement
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T17:39:41.261924+00:00
-- url     : https://prove2.me/submissions/f0f5c24b-1189-4a76-81fd-e6ca898b6d4a

import Mathlib

namespace PvsNPSparseMonomialProbes

open scoped symmDiff

variable {Index : Type*} [DecidableEq Index]

/-- Number of support points that contain every coordinate in the probe. -/
def momentCount (points : Finset (Finset Index)) (probe : Finset Index) : ℕ :=
  (points.filter (fun point => probe ⊆ point)).card

private theorem card_gt_one_of_even_empty {points : Finset (Finset Index)}
    (nonempty : points.Nonempty) (evenEmpty : Even (momentCount points ∅)) :
    1 < points.card := by
  have evenCard : Even points.card := by simpa [momentCount] using evenEmpty
  have cardPositive := Finset.card_pos.mpr nonempty
  rw [Nat.even_iff] at evenCard
  omega

/-- A nonempty set of Boolean vectors with all moments through order `order`
even has at least `2 ^ (order + 1)` vectors. -/
theorem card_of_even_small_moments (order : ℕ) (points : Finset (Finset Index))
    (nonempty : points.Nonempty)
    (vanishes : ∀ probe, probe.card ≤ order → Even (momentCount points probe)) :
    2 ^ (order + 1) ≤ points.card := by
  induction order generalizing points with
  | zero =>
    have atLeastTwo := card_gt_one_of_even_empty nonempty (vanishes ∅ (by simp))
    simpa using (show 2 ≤ points.card by omega)
  | succ order ih =>
    have atLeastTwo := card_gt_one_of_even_empty nonempty (vanishes ∅ (by simp))
    obtain ⟨first, second, firstMem, secondMem, distinct⟩ :=
      Finset.one_lt_card_iff.mp atLeastTwo
    have differs : ∃ coord, ¬ (coord ∈ first ↔ coord ∈ second) := by
      by_contra! same
      exact distinct (Finset.ext same)
    obtain ⟨coord, different⟩ := differs
    let inside := points.filter (fun point => coord ∈ point)
    let outside := points.filter (fun point => coord ∉ point)
    have nonemptyParts : inside.Nonempty ∧ outside.Nonempty := by
      by_cases present : coord ∈ first
      · have absent : coord ∉ second := fun secondPresent =>
          different (iff_of_true present secondPresent)
        exact ⟨⟨first, Finset.mem_filter.mpr ⟨firstMem, present⟩⟩,
          ⟨second, Finset.mem_filter.mpr ⟨secondMem, absent⟩⟩⟩
      · have secondPresent : coord ∈ second := by
          by_contra secondAbsent
          exact different (iff_of_false present secondAbsent)
        exact ⟨⟨second, Finset.mem_filter.mpr ⟨secondMem, secondPresent⟩⟩,
          ⟨first, Finset.mem_filter.mpr ⟨firstMem, present⟩⟩⟩
    have insideVanishes (probe : Finset Index) (small : probe.card ≤ order) :
        Even (momentCount inside probe) := by
      have eq : momentCount inside probe = momentCount points (insert coord probe) := by
        simp only [momentCount, inside, Finset.filter_filter, Finset.insert_subset_iff, and_comm]
      rw [eq]
      exact vanishes _ ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right small 1))
    have outsideVanishes (probe : Finset Index) (small : probe.card ≤ order) :
        Even (momentCount outside probe) := by
      have eq : momentCount inside probe + momentCount outside probe = momentCount points probe := by
        simpa only [momentCount, inside, outside, Finset.filter_filter, and_comm] using
          Finset.card_filter_add_card_filter_not
            (s := points.filter (fun point => probe ⊆ point))
            (fun point : Finset Index => coord ∈ point)
      have total := vanishes probe (Nat.le_succ_of_le small)
      have part := insideVanishes probe small
      rw [Nat.even_iff] at total part ⊢
      omega
    have largeInside := ih inside nonemptyParts.1 insideVanishes
    have largeOutside := ih outside nonemptyParts.2 outsideVanishes
    have sumCards : inside.card + outside.card = points.card :=
      Finset.card_filter_add_card_filter_not (s := points)
        (fun point : Finset Index => coord ∈ point)
    calc
      2 ^ (order + 1 + 1) = 2 ^ (order + 1) * 2 := pow_succ _ _
      _ ≤ inside.card + outside.card := by
        simpa only [Nat.mul_two] using Nat.add_le_add largeInside largeOutside
      _ = points.card := sumCards

private theorem card_symmDiff_add_twice_inter {α : Type*} [DecidableEq α]
    (first second : Finset α) :
    (first ∆ second).card + 2 * (first ∩ second).card = first.card + second.card := by
  have disjoint : Disjoint (first \ second) (second \ first) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint]
  have firstSplit := Finset.card_sdiff_add_card_inter first second
  have secondSplit := Finset.card_sdiff_add_card_inter second first
  rw [Finset.inter_comm second first] at secondSplit
  omega

/-- Two sparse families with fewer than `2 ^ (order + 1)` points in total
are equal whenever their inclusion-count parities agree through that order. -/
theorem eq_of_small_moment_agreement (order : ℕ) (first second : Finset (Finset Index))
    (small : first.card + second.card < 2 ^ (order + 1))
    (agree : ∀ probe, probe.card ≤ order →
      momentCount first probe % 2 = momentCount second probe % 2) :
    first = second := by
  by_contra distinct
  have evenMoments (probe : Finset Index) (sizeBound : probe.card ≤ order) :
      Even (momentCount (first ∆ second) probe) := by
    have filtered : (first ∆ second).filter (fun x => probe ⊆ x) =
        first.filter (fun x => probe ⊆ x) ∆ second.filter (fun x => probe ⊆ x) := by
      ext point
      simp only [Finset.mem_filter, Finset.mem_symmDiff]
      tauto
    have split := card_symmDiff_add_twice_inter
      (first.filter (fun x => probe ⊆ x)) (second.filter (fun x => probe ⊆ x))
    have parity := agree probe sizeBound
    rw [Nat.even_iff]
    unfold momentCount at parity ⊢
    rw [filtered]
    omega
  have lower := card_of_even_small_moments order (first ∆ second)
    (Finset.symmDiff_nonempty.mpr distinct) evenMoments
  have upper := card_symmDiff_add_twice_inter first second
  omega

end PvsNPSparseMonomialProbes

theorem solution {Index : Type*} [DecidableEq Index]
    (order : ℕ) (first second : Finset (Finset Index))
    (small : first.card + second.card < 2 ^ (order + 1))
    (agree : ∀ probe : Finset Index, probe.card ≤ order →
      (first.filter (fun point => probe ⊆ point)).card % 2 =
        (second.filter (fun point => probe ⊆ point)).card % 2) :
    first = second :=
  PvsNPSparseMonomialProbes.eq_of_small_moment_agreement order first second small agree
