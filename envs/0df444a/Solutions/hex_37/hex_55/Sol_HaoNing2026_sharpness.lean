-- Prove2me | solution 1 for HaoNing2026.sharpness
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-10T16:20:45.903499+00:00
-- url     : https://prove2.me/submissions/ff1428ad-730a-40d2-b706-3818df9efacf

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

open HaoNing2026

namespace P2MHole01_d1ac4b36
universe u_1
theorem solution (Z : Type u_1) [inst : Fintype Z] [inst_1 : Nontrivial Z] :
  (2 : ℕ) ≤ leastPrimeDivisor Z := by
  have hlt : 1 < Fintype.card Z := Fintype.one_lt_card_iff_nontrivial.2 inst_1
  have hc : Fintype.card Z ≠ 1 := Ne.symm (Nat.ne_of_lt hlt)
  exact Nat.Prime.two_le (Nat.minFac_prime hc)
end P2MHole01_d1ac4b36

/-- `p(Z) := (Fintype.card Z).minFac ≥ 2` when `Z` is nontrivial. -/
lemma k_ge_two (Z : Type*) [Fintype Z] [Nontrivial Z] : 2 ≤ leastPrimeDivisor Z := by
  (first | exact P2MHole01_d1ac4b36.solution Z | (apply P2MHole01_d1ac4b36.solution <;> assumption))

/- Helper lemmas for `sums_collide` and `solution`. -/

/-- The index `i` with `σ i = s` is forced to be `σ.symm s`. -/
lemma sums_preimage_of_eq {k : ℕ} (σ : Equiv.Perm (Fin k)) (s i : Fin k) (hi : σ i = s) :
    i = σ.symm s := by
  have : σ i = σ (σ.symm s) := by
    rw [Equiv.apply_symm_apply σ s]
    exact hi
  exact σ.injective this

/-- At the index `p` with `σ p = s`, the sum is `(p.1 + 1) • x`. -/
lemma sums_star_sum {Z : Type*} [AddCommGroup Z] (k : ℕ) (x : Z) (σ : Equiv.Perm (Fin k))
    (s p : Fin k) (hp : σ p = s) :
    p.1 • x + (if σ p = s then x else 0) = (p.1 + 1) • x := by
  rw [if_pos hp]
  exact (succ_nsmul x p.1).symm

/-- If `p.1 + 1 < k`, the sum at `p` collides with the sum at index `p.1 + 1`. -/
lemma sums_collide_lo {Z : Type*} [AddCommGroup Z] (k : ℕ) (x : Z) (σ : Equiv.Perm (Fin k))
    (s p : Fin k) (hp : σ p = s) (hlt : p.1 + 1 < k) :
    ∃ j : Fin k, j ≠ p ∧
      p.1 • x + (if σ p = s then x else 0) = j.1 • x + (if σ j = s then x else 0) := by
  let j := (Fin.mk (p.1 + 1) hlt : Fin k)
  have hjn : j ≠ p := by
    intro h
    have h1 : j.1 = p.1 := congrArg Fin.val h
    have h2 : j.1 = p.1 + 1 := by simpa [j]
    omega
  have hσj : σ j ≠ s := by
    intro h
    have : σ j = σ p := by rw [hp]; exact h
    exact hjn (σ.injective this)
  exact ⟨j, hjn, by
    have hleft : p.1 • x + (if σ p = s then x else 0) = (p.1 + 1) • x :=
      sums_star_sum k x σ s p hp
    have hright : j.1 • x + (if σ j = s then x else 0) = j.1 • x := by
      simp [hσj]
    simpa [hleft, hright, j]⟩

/-- If `p.1 = k - 1`, the sum at `p` is `0` and collides with the sum at `s`. -/
lemma sums_collide_hi {Z : Type*} [AddCommGroup Z] (k : ℕ) (hk2 : 2 ≤ k) (x : Z)
    (hx : addOrderOf x = k) (σ : Equiv.Perm (Fin k)) (s p : Fin k)
    (hs0 : s.1 = 0) (hp : σ p = s) (hlast : p.1 = k - 1) :
    ∃ j : Fin k, j ≠ p ∧
      p.1 • x + (if σ p = s then x else 0) = j.1 • x + (if σ j = s then x else 0) := by
  have hkx : k • x = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp (by simpa [hx] using Nat.dvd_refl k)
  have hsp : σ s ≠ s := by
    intro h
    have : σ s = σ p := by rw [hp]; exact h
    have hs : s = p := σ.injective this
    have hs1 : s.1 = p.1 := congrArg Fin.val hs
    have hk1 : k = 1 := by
      have : 0 = k - 1 := by simpa [hs0, hlast] using hs1
      omega
    omega
  exact ⟨s, by
    intro h
    have hs1 : s.1 = p.1 := congrArg Fin.val h
    have hk1 : k = 1 := by
      have : 0 = k - 1 := by simpa [hs0, hlast] using hs1
      omega
    omega, by
    have hleft : p.1 • x + (if σ p = s then x else 0) = 0 := by
      rw [sums_star_sum k x σ s p hp, hlast, Nat.sub_add_cancel (Nat.le_of_succ_le hk2)]
      exact hkx
    have hright : s.1 • x + (if σ s = s then x else 0) = 0 := by
      simp [hs0, hsp, nsmul_zero]
    simpa [hleft, hright]⟩

/-- A finite nontrivial type has at least two elements. -/
lemma card_ge_two {Z : Type*} [Fintype Z] [Nontrivial Z] : 2 ≤ Fintype.card Z := by
  by_contra h
  push_neg at h
  have hle : Fintype.card Z ≤ 1 := by omega
  have heq : ∀ a b : Z, a = b := Fintype.card_le_one_iff.mp hle
  obtain ⟨u, v, huv⟩ := Nontrivial.exists_pair_ne (α := Z)
  exact huv (heq u v)

/-- The least prime divisor of a number `≥ 2` is prime. -/
lemma minFac_prime_of_two {n : ℕ} (h : 2 ≤ n) : Nat.Prime (n.minFac) := by
  exact Nat.minFac_prime (by omega)

/-- The least prime divisor of a number `≥ 2` divides it. -/
lemma minFac_dvd_of_two {n : ℕ} (h : 2 ≤ n) : n.minFac ∣ n := by
  exact Nat.minFac_dvd n

/-- `i • x` and `j • x` are distinct when `i, j < addOrderOf x`. -/
lemma nsmul_inj_below_order {Z : Type*} [AddCommGroup Z] (x : Z) (i j : ℕ)
    (hi : i < addOrderOf x) (hj : j < addOrderOf x) (h : i • x = j • x) : i = j := by
  exact nsmul_injOn_Iio_addOrderOf hi hj h

/-- A finite abelian group has an element of order `k` if `k` is prime and `k ∣ card`. -/
lemma exists_elem_order {Z : Type*} [AddCommGroup Z] [Fintype Z] (k : ℕ)
    (hprime : Nat.Prime k) (hdvd : k ∣ Fintype.card Z) :
    ∃ x : Z, addOrderOf x = k := by
  haveI : Fact (Nat.Prime k) := ⟨hprime⟩
  exact exists_prime_addOrderOf_dvd_card k hdvd

/- Sharpness collision: if `x` has order `k ≥ 2`, `a i := i • x` and `b` is the
   single nonzero vector `b s := x` at `s = 0 : Fin k`, then for every
   permutation `σ` two of the sums `a i + b (σ i)` coincide. -/
lemma sums_collide {Z : Type*} [AddCommGroup Z] (k : ℕ) (hk2 : 2 ≤ k) (x : Z)
    (hx : addOrderOf x = k) (σ : Equiv.Perm (Fin k)) :
    let s := (Fin.mk 0 (Nat.zero_lt_one.trans_le (Nat.le_of_succ_le hk2)) : Fin k)
    ∃ i j : Fin k, i ≠ j ∧
      i.1 • x + (if σ i = s then x else 0) = j.1 • x + (if σ j = s then x else 0) := by
  let s := (Fin.mk 0 (Nat.zero_lt_one.trans_le (Nat.le_of_succ_le hk2)) : Fin k)
  let p := σ.symm s
  have hp : σ p = s := by simp [p]
  have hs0 : s.1 = 0 := by simp [s]
  by_cases hlt : p.1 + 1 < k
  · obtain ⟨j, hjn, hjeq⟩ := sums_collide_lo k x σ s p hp hlt
    exact ⟨p, j, fun h => hjn h.symm, hjeq⟩
  · have hlast : p.1 = k - 1 := by
      have hle : p.1 + 1 ≤ k := by omega
      omega
    obtain ⟨j, hjn, hjeq⟩ := sums_collide_hi k hk2 x hx σ s p hs0 hp hlast
    exact ⟨p, j, fun h => hjn h.symm, hjeq⟩

namespace P2MHole03_4fd9ffaa
universe u_1
theorem solution (Z : Type u_1) [inst : AddCommGroup Z] [inst_1 : Fintype Z] [inst_2 : Nontrivial Z] :
  let k := leastPrimeDivisor Z;
  k = leastPrimeDivisor Z → (2 : ℕ) ≤ k → Fintype.card Z ≠ (1 : ℕ) → k = (Fintype.card Z).minFac := by
  aesop
end P2MHole03_4fd9ffaa

theorem solution (Z : Type*) [AddCommGroup Z] [Fintype Z] [Nontrivial Z] :
    ∃ a b : Fin (leastPrimeDivisor Z) → Z, Function.Injective a ∧ ¬ HasDistinctSums a b := by
  set k := leastPrimeDivisor Z with hk
  have hk2 : 2 ≤ k := k_ge_two Z
  have hcard : 2 ≤ Fintype.card Z := card_ge_two
  have hne1 : Fintype.card Z ≠ 1 := by
    intro h
    rw [h] at hcard
    omega
  have hk' : k = (Fintype.card Z).minFac := (by first | exact P2MHole03_4fd9ffaa.solution Z | (apply P2MHole03_4fd9ffaa.solution <;> assumption))
  have hdvd : k ∣ Fintype.card Z := by
    simpa [hk'] using minFac_dvd_of_two hcard
  obtain ⟨x, hx⟩ : ∃ x : Z, addOrderOf x = k :=
    exists_elem_order k (by simpa [hk'] using minFac_prime_of_two hcard) hdvd
  set s := (Fin.mk 0 (Nat.zero_lt_one.trans_le (Nat.le_of_succ_le hk2)) : Fin k)
  set a : Fin k → Z := fun i => i.1 • x
  set b : Fin k → Z := fun j => if j = s then x else 0
  refine ⟨a, b, ?_, ?_⟩
  · intro i j h
    have hi : i.1 < addOrderOf x := by simpa [hx] using i.isLt
    have hj : j.1 < addOrderOf x := by simpa [hx] using j.isLt
    exact Fin.val_inj.mp (nsmul_inj_below_order x i.1 j.1 hi hj (by simpa [a] using h))
  · intro h
    obtain ⟨σ, hσ⟩ := h
    obtain ⟨i, j, hij, heq⟩ := sums_collide k hk2 x hx σ
    exact hij (hσ heq)
