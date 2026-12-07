-- Prove2me | solution 1 for PvsNP.FinitePathMultiplicities.path_sum_determined_by_capped_counts
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T10:18:01.842151+00:00
-- url     : https://prove2.me/submissions/c0f01cd6-5056-4367-955d-726390aff035

import Mathlib

set_option autoImplicit false

namespace PvsNP.FinitePathMultiplicities

private theorem repeat_after_collision {A : Type} [AddMonoid A] (a : A)
    {i j n : ℕ} (ordered : i < j) (equal : i • a = j • a) (late : i ≤ n)
    (count : ℕ) : (n + count * (j-i)) • a = n • a := by
  let period := j-i
  have step (m : ℕ) (after : i ≤ m) : (m + period) • a = m • a := by
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le after
    have reindex : i+extra+period = j+extra := by dsimp [period]; omega
    rw [reindex, add_nsmul, ← equal, ← add_nsmul]
  change (n+count*period) • a = n • a
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, step _ (by omega), ih]

/-- The factorial of the carrier size is a simultaneous eventual period for
the number of copies of every element in a finite additive monoid. -/
theorem common_period {A : Type} [Fintype A] [AddMonoid A] (a : A) (n : ℕ)
    (late : Fintype.card A ≤ n) : (n+(Nat.factorial (Fintype.card A))) • a = n • a := by
  let size := Fintype.card A
  change (n+Nat.factorial size) • a = n • a
  obtain ⟨left, right, distinct, same⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun t : Fin (size+1) => t.val • a) (by
      simp [size])
  have ordered (i j : Fin (size+1)) (lt : i.val < j.val) (same : i.val • a = j.val • a) :
      (n+Nat.factorial size) • a = n • a := by
    have positive : 0 < j.val-i.val := by omega
    have within : j.val-i.val ≤ size := by have bound := j.isLt; omega
    obtain ⟨count, eq⟩ := Nat.dvd_factorial positive within
    have after : i.val ≤ n := by have bound := i.isLt; change size ≤ n at late; omega
    rw [eq, Nat.mul_comm]
    exact repeat_after_collision a lt same after count
  have valuesDistinct : left.val ≠ right.val := fun h => distinct (Fin.ext h)
  rcases lt_or_gt_of_ne valuesDistinct with less | greater
  · exact ordered left right less same
  · exact ordered right left greater same.symm

private theorem common_period_multiple {A : Type} [Fintype A] [AddMonoid A] (a : A) (n count : ℕ)
    (late : Fintype.card A ≤ n) : (n+count*(Nat.factorial (Fintype.card A))) • a = n • a := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, common_period _ _ (by omega), ih]

/-- Capped counts together with a residue recover every repeated contribution.
No cancellation, inverses or commutative multiplication are needed. -/
theorem repeated_value_of_cap_and_residue {A : Type} [Fintype A] [AddMonoid A] (a : A)
    (n m : ℕ) (cap : min n (Fintype.card A) = min m (Fintype.card A))
    (residue : n % (Nat.factorial (Fintype.card A)) = m % (Nat.factorial (Fintype.card A))) :
    n • a = m • a := by
  wlog ordered : n ≤ m generalizing n m
  · exact (this m n cap.symm residue.symm (by omega)).symm
  by_cases early : n < Fintype.card A
  · have same : n = m := by omega
    rw [same]
  · obtain ⟨count, rfl⟩ := (Nat.modEq_iff_exists_eq_add ordered).mp residue
    rw [Nat.mul_comm (Nat.factorial (Fintype.card A)) count]
    exact (common_period_multiple a n count (by omega)).symm

/-- A sum of arbitrarily many path weights is determined by the capped
multiplicity and residue of each element of the finite weight alphabet. -/
theorem grouped_sum_of_cap_and_residue {A ι κ : Type} [Fintype A] [DecidableEq A] [AddCommMonoid A]
    (first : Finset ι) (second : Finset κ) (weight₁ : ι → A) (weight₂ : κ → A)
    (caps : ∀ a, min (first.filter fun i => weight₁ i = a).card (Fintype.card A) =
      min (second.filter fun i => weight₂ i = a).card (Fintype.card A))
    (residues : ∀ a, (first.filter fun i => weight₁ i = a).card % (Nat.factorial (Fintype.card A)) =
      (second.filter fun i => weight₂ i = a).card % (Nat.factorial (Fintype.card A))) :
    ∑ i ∈ first, weight₁ i = ∑ i ∈ second, weight₂ i := by
  classical
  have grouping {I : Type} (paths : Finset I) (weight : I → A) :
      ∑ i ∈ paths, weight i = ∑ a : A, (paths.filter fun i => weight i = a).card • a := by
    calc
      _ = ∑ a : A, ∑ i ∈ paths.filter (fun i => weight i = a), weight i := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_univ (weight i)) weight
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        rw [← Finset.sum_const]
        exact Finset.sum_congr rfl (fun _ hi => (Finset.mem_filter.mp hi).2)
  rw [grouping first weight₁, grouping second weight₂]
  exact Finset.sum_congr rfl (fun a _ => repeated_value_of_cap_and_residue a _ _ (caps a) (residues a))

#print axioms common_period
#print axioms grouped_sum_of_cap_and_residue

end PvsNP.FinitePathMultiplicities

theorem solution {A ι κ : Type} [Fintype A] [DecidableEq A] [AddCommMonoid A]
    (first : Finset ι) (second : Finset κ) (weight₁ : ι → A) (weight₂ : κ → A)
    (caps : ∀ a, min (first.filter fun i => weight₁ i = a).card (Fintype.card A) =
      min (second.filter fun i => weight₂ i = a).card (Fintype.card A))
    (residues : ∀ a, (first.filter fun i => weight₁ i = a).card % (Nat.factorial (Fintype.card A)) =
      (second.filter fun i => weight₂ i = a).card % (Nat.factorial (Fintype.card A))) :
    ∑ i ∈ first, weight₁ i = ∑ i ∈ second, weight₂ i := by
  exact PvsNP.FinitePathMultiplicities.grouped_sum_of_cap_and_residue first second weight₁ weight₂ caps residues
