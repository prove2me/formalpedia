-- Prove2me | solution 1 for PrimeGap186.trial_dyadic_convolution
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:00:07.496636+00:00
-- url     : https://prove2.me/submissions/234b5f51-d541-4337-a1f3-d7288b56e807

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set PrimeGap186
namespace PrimeGap186.Dyadic
lemma roots {R : Type} [CommRing R] (n : ℕ) (x : R) (hx : x^(2^n : ℕ) = -1)
    (q : ℕ) (hq : 0 < q) (hb : q < 4*2^n) :
    (∑ i ∈ Finset.range (2*2^n), (x^q)^i) =
      if q = 2*2^n then ((2*2^n : ℕ):R) else 0 := by
  induction n generalizing x q with
  | zero =>
    simp only [pow_zero,pow_one] at hx hb ⊢
    subst x
    have : q = 1 ∨ q = 2 ∨ q = 3 := by omega
    rcases this with rfl|rfl|rfl <;> norm_num [Finset.sum_range_succ]
  | succ n ih =>
    rw [two_mul (2^(n+1)), Finset.sum_range_add]
    have eq (i : ℕ) : (x^q)^(2^(n+1)+i) = (-1:R)^q * (x^q)^i := by
      rw [pow_add,← pow_mul,Nat.mul_comm q, pow_mul,hx]
    simp_rw [eq]
    rw [← Finset.mul_sum]
    rcases Nat.even_or_odd q with he|ho
    · obtain ⟨k,hk⟩ := he
      rw [← two_mul] at hk
      subst q
      rw [pow_mul (-1:R), neg_one_sq,one_pow,one_mul,pow_mul x]
      have h2 : (x^2)^(2^n) = -1 := by rw [← pow_mul,← pow_succ'];exact hx
      rw [show (2:ℕ)^(n+1) = 2*2^n by rw [pow_succ'],ih (x^2) h2 k (by omega)
        (by rw [pow_succ'] at hb; omega)]
      by_cases h : k = 2*2^n
      · rw [if_pos h,if_pos (by omega)]
        push_cast
        ring
      · rw [if_neg h,if_neg (by omega),add_zero]
    · rw [ho.neg_one_pow,neg_one_mul,add_neg_cancel,if_neg]
      obtain ⟨k,hk⟩ := ho
      omega
end PrimeGap186.Dyadic
open PrimeGap186.Dyadic
set_option maxHeartbeats 1400000 in
theorem solution {R : Type} [CommRing R] (n N r : ℕ) (x u : R)
    (hx : x^(2^n : ℕ) = -1) (hu : u * ((2*2^n : ℕ):R) = 1)
    (hN : 2*N ≤ 2*2^n) (hr : r < N) (a b : ℕ → R) :
    let H := 2*2^n
    let F := fun (v : ℕ → R) (i : ℕ) => ∑ j ∈ Finset.range N, v j * (x^i)^j
    u * (∑ i ∈ Finset.range H, (x^i)^(H-r) * (F a i * F b i)) =
      ∑ j ∈ Finset.range (r+1), a j * b (r-j) := by
  intro H F
  have inv (j k : ℕ) (hj : j < N) (hk : k < N) :
      u * (∑ i ∈ Finset.range H, (x^i)^(H-r) *
        (a j * (x^i)^j * (b k * (x^i)^k))) =
        if j+k = r then a j * b k else 0 := by
    let q := H-r+j+k
    have HN : 2*N ≤ H := hN
    have eq (i : ℕ) : (x^i)^(H-r) * (a j * (x^i)^j * (b k * (x^i)^k)) =
        (x^q)^i * (a j * b k) := by
      rw [← pow_mul x q i,Nat.mul_comm q,pow_mul]
      unfold q
      rw [pow_add,pow_add]
      ring
    simp_rw [eq]
    rw [← Finset.sum_mul,← mul_assoc]
    have hq : 0 < q := by unfold q;omega
    have hb : q < 4*2^n := by unfold q H; omega
    rw [roots n x hx q hq hb]
    by_cases h : j+k = r
    · rw [if_pos h,if_pos (show q = H by unfold q;omega),hu,one_mul]
    · rw [if_neg h,if_neg (show q ≠ H by unfold q;omega),mul_zero,zero_mul]
  unfold F
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have row (j : ℕ) (hj : j ∈ Finset.range N) :
      (∑ i ∈ Finset.range H, ∑ k ∈ Finset.range N, u * ((x^i)^(H-r) *
        (a j * (x^i)^j * (b k * (x^i)^k)))) =
      if j ≤ r then a j * b (r-j) else 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun k hk =>
      inv j k (Finset.mem_range.mp hj) (Finset.mem_range.mp hk)) ?_
    by_cases h : j ≤ r
    · rw [if_pos h,Finset.sum_eq_single (r-j)]
      · rw [if_pos (by omega)]
      · intro k _ hne
        rw [if_neg (by omega)]
      · intro hnot
        exact (hnot (Finset.mem_range.mpr (by omega))).elim
    · rw [if_neg h]
      exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
  refine Eq.trans (Finset.sum_congr rfl row) ?_
  rw [← Finset.sum_filter]
  have e : (Finset.range N).filter (fun j => j ≤ r) = Finset.range (r+1) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_range]
    omega
  rw [e]
