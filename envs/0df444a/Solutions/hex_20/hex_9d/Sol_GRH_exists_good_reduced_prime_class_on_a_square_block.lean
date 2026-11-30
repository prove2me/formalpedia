-- Prove2me | solution 1 for GRH.exists_good_reduced_prime_class_on_a_square_block
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T07:22:00.697146+00:00
-- url     : https://prove2.me/submissions/00c095fc-1025-4786-a1dc-ddfe0f33e6d9

import Mathlib
import Theorems.hex_bc.hex_19.Thm_FamousTheorems_bertrand
import Theorems.hex_f1.hex_d9.Thm_GRH_exceptional_prime_classes_for_square_block_power_cancellation

open Finset GRH.MaximalMoebius

private lemma exponential_budget (m : ℕ) (hm : 20 ≤ m) :
    32 * (2 * (m : ℝ) + 11)^2 + 128 < (2 : ℝ)^m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Nat.cast_succ, pow_succ (2 : ℝ) n]
    have hp : (2 * ((n : ℝ) + 1) + 11)^2 ≤ 2 * (2 * (n : ℝ) + 11)^2 := by
      nlinarith only [sq_nonneg (n : ℝ), Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ 2 * (32 * (2 * (n : ℝ) + 11)^2 + 128) := by linarith only [hp]
      _ < 2 * (2 : ℝ)^n := mul_lt_mul_of_pos_left ih (by norm_num)
      _ = _ := by ring

private lemma endpointWeight_one_le {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    1 ≤ endpointWeight c N := by
  have hN : 1 ≤ (N : ℝ) + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hL : 1 ≤ 1 + Real.log ((N : ℝ) + 1) :=
    le_add_of_nonneg_right (Real.log_nonneg hN)
  have hden : 0 < 1 + Real.log (1 + Real.log ((N : ℝ) + 1)) :=
    add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg hL)
  unfold endpointWeight
  exact Real.one_le_exp (mul_nonneg hc
    (Real.rpow_nonneg (div_nonneg (zero_le_one.trans hL) hden.le) _))

theorem solution :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 20 ≤ m →
      let Q : ℕ := 2^m
      ∃ p : Nat.Primes, Q < p.val ∧ p.val ≤ 2*Q ∧
        ∃ a : ZMod p.val, a ≠ 0 ∧ ∀ v : ℕ,
          Q^2 ≤ v^2 → v^2 ≤ (2*Q)^2 →
          |primeResidual ⟨p,a⟩ v| ≤ K * ((v:ℝ)^2+1)^(3/4:ℝ) := by
  classical
  obtain ⟨c,hc,K,hK,hbound⟩ := GRH.exceptional_prime_classes_for_square_block_power_cancellation
  refine ⟨K, hK, ?_⟩
  intro m hm
  let Q : ℕ := 2^m
  let J : ℕ := 2*(m+1)
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hQbig : 32 * (2 * (m : ℝ) + 11)^2 + 128 < (Q : ℝ) := by
    simpa [Q] using exponential_budget m hm
  have hQ3 : (3 : ℝ) ≤ Q := by nlinarith only [hQbig, sq_nonneg (2*(m:ℝ)+11)]
  have hQ0 : 0 < (Q : ℝ) := by exact_mod_cast hQ
  obtain ⟨p,hp,hpQ,hp2Q⟩ := FamousTheorems.bertrand Q hQ.ne'
  let p' : Nat.Primes := ⟨p,hp⟩
  let P : Finset Nat.Primes := {p'}
  have hP : ∀ a ∈ P, Q < a.val ∧ a.val ≤ 2*Q := by
    intro a ha
    have h : a = p' := Finset.mem_singleton.mp ha
    subst a
    exact ⟨hpQ,hp2Q⟩
  have hXn : (2 : ℕ)^J = (2*Q)^2 := by
    dsimp [J,Q]
    rw [Nat.mul_comm 2 (m+1), pow_mul, pow_succ (2 : ℕ) m]
    ring
  have hXr : (2 : ℝ)^J = (2*(Q:ℝ))^2 := by exact_mod_cast hXn
  have hT : ((((Q : ℝ)^2)^(3/4:ℝ)))^2 = (Q:ℝ)^3 := by
    rw [← Real.rpow_natCast (((Q:ℝ)^2)^(3/4:ℝ)) 2,
      ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (Q:ℝ) 2, ← Real.rpow_mul hQ0.le]
    norm_num [Real.rpow_natCast]
  have henergy : energyBound Q J < (Q:ℝ) * (Q:ℝ)^3 * Q := by
    unfold energyBound
    dsimp only
    rw [hXr, Real.sqrt_sq (by positivity)]
    have hcubes : (Q:ℝ)^3 ≤ (Q:ℝ)^4 := by
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) (by linarith)
    calc
      _ = 32 * (2*(m:ℝ)+11)^2 * (Q:ℝ)^4 + 128*(Q:ℝ)^3 := by
        dsimp [J]
        push_cast
        field_simp
        ring
      _ ≤ (32 * (2*(m:ℝ)+11)^2 + 128) * (Q:ℝ)^4 := by
        linarith only [mul_le_mul_of_nonneg_left hcubes (by norm_num : (0:ℝ) ≤ 128)]
      _ < (Q:ℝ) * (Q:ℝ)^4 := mul_lt_mul_of_pos_right hQbig (by positivity)
      _ = _ := by ring
  let bad := exceptionalClasses P (2^J) (fun i v =>
    (2:ℝ)^J / 4 ≤ (v:ℝ)^2 ∧
    ((v:ℝ)^2+1)^(1-(3/4:ℝ)) ≤ (i.1.val:ℝ)*endpointWeight c (v^2) ∧
    K*((v:ℝ)^2+1)^(3/4:ℝ) < |primeResidual i v|)
  have hbad := hbound Q J hQ P hP (3/4) (by norm_num) (by norm_num)
  change (Q:ℝ)*(((2:ℝ)^J/4)^(3/4:ℝ))^2*(bad.card:ℝ) ≤ energyBound Q J at hbad
  rw [hXr, show (2*(Q:ℝ))^2/4 = (Q:ℝ)^2 by ring, hT] at hbad
  have hbadcard : bad.card < Q := by
    have hlt : (bad.card:ℝ) < (Q:ℝ) :=
      lt_of_mul_lt_mul_left (hbad.trans_lt henergy) (mul_pos hQ0 (pow_pos hQ0 3)).le
    exact_mod_cast hlt
  have hclasses : (classes P).card = p := by
    unfold classes
    rw [Finset.card_sigma]
    simp only [P, Finset.sum_singleton]
    letI : NeZero p := ⟨hp.ne_zero⟩
    exact ZMod.card p
  let zeroClass : PrimeClass := ⟨p',0⟩
  have hless : (insert zeroClass bad).card < (classes P).card := by
    rw [hclasses]
    have hc' := Finset.card_insert_le zeroClass bad
    omega
  obtain ⟨i,hi,hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hless
  obtain ⟨pi,a⟩ := i
  have hpi : pi = p' := by
    exact Finset.mem_singleton.mp (Finset.mem_sigma.mp hi).1
  subst pi
  have haz : a ≠ 0 := by
    intro he
    subst a
    exact hnot (Finset.mem_insert_self _ _)
  refine ⟨p',hpQ,hp2Q,a,haz,?_⟩
  intro v hlow hhigh
  apply le_of_not_gt
  intro hfail
  have hlow' : (Q:ℝ)^2 ≤ (v:ℝ)^2 := by exact_mod_cast hlow
  have hhigh' : (v:ℝ)^2 ≤ (2*(Q:ℝ))^2 := by exact_mod_cast hhigh
  have Q2 : (9:ℝ) ≤ (Q:ℝ)^2 := by nlinarith only [hQ3,sq_nonneg ((Q:ℝ)-3)]
  have hy : (v:ℝ)^2+1 ≤ (Q:ℝ)^4 := by
    have hp4 := mul_le_mul_of_nonneg_right Q2 (sq_nonneg (Q:ℝ))
    nlinarith only [hhigh',Q2,hp4]
  have hroot : ((v:ℝ)^2+1)^(1/4:ℝ) ≤ Q := by
    calc
      _ ≤ ((Q:ℝ)^4)^(1/4:ℝ) := Real.rpow_le_rpow (by positivity) hy (by norm_num)
      _ = Q := by
        rw [← Real.rpow_natCast (Q:ℝ) 4, ← Real.rpow_mul hQ0.le]
        norm_num
  have hcond : ((v:ℝ)^2+1)^(1-(3/4:ℝ)) ≤ (p'.val:ℝ)*endpointWeight c (v^2) := by
    rw [show (1:ℝ)-3/4=1/4 by norm_num]
    exact hroot.trans ((show (Q:ℝ) ≤ p'.val by exact_mod_cast hpQ.le).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (endpointWeight_one_le hc.le _)))
  have hb : (⟨p',a⟩ : PrimeClass) ∈ bad := by
    change _ ∈ (classes P).filter _
    refine Finset.mem_filter.mpr ⟨hi,v,?_ ,?_ ,hcond,hfail⟩
    · simpa [hXn] using hhigh
    · rw [hXr, show (2*(Q:ℝ))^2/4 = (Q:ℝ)^2 by ring]
      exact hlow'
  exact hnot (Finset.mem_insert_of_mem hb)
