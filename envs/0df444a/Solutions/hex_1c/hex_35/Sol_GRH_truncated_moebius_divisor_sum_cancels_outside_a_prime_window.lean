-- Prove2me | solution 1 for GRH.truncated_moebius_divisor_sum_cancels_outside_a_prime_window
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-27T16:46:29.730556+00:00
-- url     : https://prove2.me/submissions/ca01e44d-e2f7-4324-97a9-13777548ba2b

import Definitions.hex_4e.hex_4b.Def_GRH_BalancedMoebius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Finset GRH.BalancedMoebius GRH.OneSidedMoebius GRH.FactorialMoebius

private theorem pairDivisors {p m : ℕ} (hp : p.Prime) (hm : p ∣ m) (V : ℕ) :
    tailDiv V m = primeWindow p V m := by
  classical
  by_cases zero : m=0
  · simp [zero,tailDiv,primeWindow]
  let S := m.divisors.filter (fun d => ¬p ∣ d)
  let T := S.image (p*·)
  let f := fun d => if V < d then mu d else 0
  have sub : S ∪ T ⊆ m.divisors := by
    intro d hd
    rcases mem_union.mp hd with h | h
    · exact (mem_filter.mp h).1
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      have cop := hp.coprime_iff_not_dvd.mpr (mem_filter.mp he).2
      exact Nat.mem_divisors.mpr ⟨cop.mul_dvd_of_dvd_of_dvd hm (Nat.dvd_of_mem_divisors (mem_filter.mp he).1),zero⟩
  have dis : Disjoint S T := by
    refine disjoint_left.mpr ?_
    intro d hs ht
    obtain ⟨e,_,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hs).2 (dvd_mul_right p e)
  have absent (d : ℕ) (hd : d ∈ m.divisors) (hn : d ∉ S ∪ T) : f d = 0 := by
    have pd : p ∣ d := by
      by_contra h
      exact hn (mem_union_left _ (mem_filter.mpr ⟨hd,h⟩))
    obtain ⟨e,rfl⟩ := pd
    have pe : p ∣ e := by
      by_contra h
      have ed : e ∣ m := (dvd_mul_left e p).trans (Nat.dvd_of_mem_divisors hd)
      exact hn (mem_union_right _ (mem_image.mpr ⟨e,mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ed,zero⟩,h⟩,rfl⟩))
    have ns : ¬Squarefree (p*e) := fun h => (Nat.squarefree_iff_prime_squarefree.mp h p hp) (Nat.mul_dvd_mul_left p pe)
    simp [f,mu,ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns]
  have mulMu (d : ℕ) (hd : d ∈ S) : mu (p*d) = -mu d := by
    have cop := hp.coprime_iff_not_dvd.mpr (mem_filter.mp hd).2
    dsimp [mu]
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime cop,ArithmeticFunction.moebius_apply_prime hp]
    push_cast
    ring
  have inc (d : ℕ) : d ≤ p*d := by
    simpa only [one_mul] using Nat.mul_le_mul_right d hp.one_le
  change (∑ d ∈ m.divisors, f d) = _
  rw [←sum_subset sub absent,sum_union dis]
  have img : (∑ d ∈ T, f d) = ∑ d ∈ S, f (p*d) := by
    apply sum_image
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [img,←sum_add_distrib]
  have paired : (∑ d ∈ S, (f d + f (p*d))) =
      -(∑ d ∈ S, if d ≤ V ∧ V < p*d then mu d else 0) := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro d hd
    by_cases lo : V < d
    · have hi : V < p*d := lo.trans_le (inc d)
      simp [f,lo,hi,mulMu d hd,not_le.mpr lo]
    · by_cases hi : V < p*d <;> simp [f,lo,hi,le_of_not_gt lo,mulMu d hd]
  rw [paired]
  unfold primeWindow
  congr 1
  unfold S
  rw [sum_filter]
  exact sum_congr rfl (fun d _ => by by_cases h : p ∣ d <;> simp [h])

private theorem countWindow (p V m : ℕ) :
    |primeWindow p V m| ≤ ((m.divisors.filter (fun d => ¬p ∣ d ∧ d ≤ V ∧ V < p*d)).card:ℝ) := by
  classical
  unfold primeWindow
  rw [abs_neg,←sum_filter]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc _ ≤ ∑ _d ∈ m.divisors.filter (fun d => ¬p ∣ d ∧ d ≤ V ∧ V < p*d), (1:ℝ) :=
            sum_le_sum (fun d _ => by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=d))
       _ = _ := by simp

private theorem primePowers {p : ℕ} (hp : p.Prime) (a V : ℕ) (hV : 1 ≤ V) :
    tailDiv V (p^(a+1)) = if V < p then -1 else 0 := by
  unfold tailDiv
  rw [Nat.sum_divisors_prime_pow hp]
  have single (i : ℕ) (hi : i ≠ 1) : (if V < p^i then mu (p^i) else 0) = 0 := by
    by_cases iz : i=0
    · simp [iz,not_lt.mpr hV]
    · simp [mu,ArithmeticFunction.moebius_apply_prime_pow hp iz,hi]
  rw [sum_eq_single 1 (fun i _ hi => single i hi) (by simp)]
  simp [mu,ArithmeticFunction.moebius_apply_prime hp]

private theorem radicalInvariant {m : ℕ} (hm : m ≠ 0) (V : ℕ) :
    tailDiv V m=tailDiv V (rad m) ∧ (rad m≤V → tailDiv V m=0) := by
  classical
  have pos : 0<rad m := Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have sub : (rad m).divisors ⊆ m.divisors := fun d hd =>
    Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans (Nat.prod_primeFactors_dvd m),hm⟩
  have eq : tailDiv V m=tailDiv V (rad m) := by
    symm
    apply sum_subset sub
    intro d hd hn
    have ns : ¬Squarefree d := by
      intro sf
      have pr := Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hm
      have dd : d ∣ rad m := by
        rw [←Nat.prod_primeFactors_of_squarefree sf]
        exact prod_dvd_prod_of_subset _ _ _ pr
      exact hn (Nat.mem_divisors.mpr ⟨dd,pos.ne'⟩)
    simp [mu,ArithmeticFunction.moebius_eq_zero_of_not_squarefree ns]
  refine ⟨eq,fun h => eq.trans ?_⟩
  exact sum_eq_zero (fun d hd => if_neg (not_lt.mpr ((Nat.le_of_dvd pos (Nat.dvd_of_mem_divisors hd)).trans h)))

theorem solution :
    (∀ (p m V : ℕ), p.Prime → p ∣ m →
      tailDiv V m = primeWindow p V m ∧
      |tailDiv V m| ≤ ((m.divisors.filter (fun d => ¬p ∣ d ∧ d ≤ V ∧ V < p*d)).card:ℝ)) ∧
    (∀ (p a V : ℕ), p.Prime → 1 ≤ V → tailDiv V (p^(a+1)) = if V < p then -1 else 0) ∧
    (∀ (m V : ℕ), m≠0 → tailDiv V m=tailDiv V (rad m) ∧ (rad m≤V → tailDiv V m=0)) := by
  refine ⟨fun p m V hp hm => ⟨pairDivisors hp hm V,?_⟩,fun p a V hp hV => primePowers hp a V hV,
    fun m V hm => radicalInvariant hm V⟩
  rw [pairDivisors hp hm V]
  exact countWindow p V m
