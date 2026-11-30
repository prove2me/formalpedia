-- Prove2me | solution 1 for ThreeSumFuture.coprime_residue_support_sieve
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:32:04.604242+00:00
-- url     : https://prove2.me/submissions/ccbf2359-7b95-4480-8329-1af5e65c6043

module

public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

open scoped BigOperators

theorem solution (A : Finset ℤ) (a : ℤ) (M : Finset ℕ) (P b D : ℕ)
    (hP : 2 ≤ P) (hmin : ∀ m ∈ M, P ≤ m)
    (hcop : ∀ i ∈ M, ∀ j ∈ M, i ≠ j → Nat.Coprime i j)
    (hsize : ∀ s ∈ A, (s-a).natAbs < P^(b+1)) :
    let filterAt := fun (T : Finset ℤ) (m : ℕ) => T.filter (fun s => m ∣ (s-a).natAbs)
    (∑ m ∈ M, (filterAt (A.erase a) m).card) ≤ b*(A.erase a).card ∧
    (b*(A.erase a).card < M.card*(D+1) →
      ∃ m ∈ M, (filterAt A m).card ≤ D+(if a ∈ A then 1 else 0) ∧
        (a ∈ filterAt A m ↔ a ∈ A)) := by
  classical
  let rel (m : ℕ) (s : ℤ) := m ∣ (s-a).natAbs
  let filterAt (T : Finset ℤ) (m : ℕ) := T.filter (rel m)
  change (∑ m ∈ M, (filterAt (A.erase a) m).card) ≤ b*(A.erase a).card ∧ _
  have bound (s : ℤ) (hs : s ∈ A.erase a) : (M.filter (fun m => rel m s)).card ≤ b := by
    let F := M.filter (fun m => rel m s)
    change F.card ≤ b
    have dvdInt : (∏ m ∈ F, (m : ℤ)) ∣ ((s-a).natAbs : ℤ) := by
      apply Finset.prod_dvd_of_coprime
      · intro i hi j hj hij
        exact (hcop i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij).isCoprime
      · intro m hm
        have hd : m ∣ (s-a).natAbs := (Finset.mem_filter.mp hm).2
        exact_mod_cast hd
    have dvdNat : (∏ m ∈ F, m) ∣ (s-a).natAbs := by
      apply Int.ofNat_dvd.mp
      simpa only [Nat.cast_prod] using dvdInt
    have positive : 0 < (s-a).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Finset.mem_erase.mp hs).1)
    have low : P^F.card ≤ ∏ m ∈ F, m := by
      calc P^F.card = ∏ _m ∈ F, P := by simp
           _ ≤ _ := Finset.prod_le_prod' (fun m hm => hmin m (Finset.mem_filter.mp hm).1)
    by_contra! hbad
    have hpow : P^(b+1) ≤ P^F.card := Nat.pow_le_pow_right (by omega) hbad
    exact (not_lt_of_ge (hpow.trans (low.trans (Nat.le_of_dvd positive dvdNat)))) (hsize s (Finset.mem_erase.mp hs).2)
  have total : (∑ m ∈ M, (filterAt (A.erase a) m).card) ≤ b*(A.erase a).card := by
    calc _ = ∑ s ∈ A.erase a, (M.filter (fun m => rel m s)).card :=
           Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := M) (t := A.erase a) rel
         _ ≤ ∑ _s ∈ A.erase a, b := Finset.sum_le_sum bound
         _ = _ := by simp [Nat.mul_comm]
  refine ⟨total, ?_⟩
  intro budget
  obtain ⟨m, hm, hc⟩ : ∃ m ∈ M, (filterAt (A.erase a) m).card ≤ D := by
    by_contra! hlarge
    have lower : M.card*(D+1) ≤ ∑ m ∈ M, (filterAt (A.erase a) m).card := by
      calc _ = ∑ _m ∈ M, (D+1) := by simp
           _ ≤ _ := Finset.sum_le_sum (fun m hm => hlarge m hm)
    omega
  change ∃ m ∈ M, (filterAt A m).card ≤ D+(if a∈A then 1 else 0) ∧ _
  have ht : a∈filterAt A m ↔ a∈A := by simp [filterAt, rel]
  refine ⟨m, hm, ?_, ht⟩
  have he : (filterAt A m).erase a = filterAt (A.erase a) m := by
    ext s
    simp [filterAt, and_left_comm, and_comm]
  by_cases ha : a∈A
  · have hz := Finset.card_erase_add_one (ht.mpr ha)
    rw [he] at hz
    simp only [ha, if_true]
    omega
  · have hn := Finset.erase_eq_of_notMem (fun h => ha (ht.mp h))
    rw [hn] at he
    simpa [ha, he] using hc
