-- Prove2me | solution 1 for SymQStab.Nine.endpointBoundaries
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T01:55:19.516497+00:00
-- url     : https://prove2.me/submissions/b1418d45-00af-4645-816e-82e2b251dfd9

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ),
      IsBalanced f → IsBounded f →
      expect (fun x => F9 (noiseOp 0 f x)) = F9 0) ∧
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ),
      IsBalanced f → IsBounded f →
      expect (fun x => F9 (noiseOp 1 f x)) ≤ F9 1) := by 
  constructor
  · intro N f hbal hbdd
    have hsum0 : (∑ y : Fin N → Bool, f y) = 0 := hbal
    have hop0 : ∀ x : Fin N → Bool, noiseOp (N := N) 0 f x = 0 := by
      intro x
      unfold noiseOp
      have hk : ∀ y : Fin N → Bool, noiseKernel (N := N) 0 x y = (1 / 2 : ℝ) ^ N := by
        intro y
        have hstep : ∀ i : Fin N,
            (if x i = y i then (1 + 0) / 2 else (1 - 0) / 2 : ℝ) = (1 / 2 : ℝ) := by
          intro i
          split_ifs <;> norm_num
        have hprod : noiseKernel (N := N) 0 x y = ∏ i : Fin N, (1 / 2 : ℝ) := by
          unfold noiseKernel
          refine Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl ?_
          intro i _
          exact hstep i
        rw [hprod]
        simp [Finset.prod_const]
      simp_rw [hk]
      rw [← Finset.mul_sum]
      rw [hsum0]
      simp
    simp_rw [hop0]
    unfold expect
    have hF90 : F9 0 = 0 := by norm_num [F9]
    rw [hF90]
    simp
  · intro N f hbal hbdd
    have hop1 : ∀ x : Fin N → Bool, noiseOp (N := N) 1 f x = f x := by
      intro x
      unfold noiseOp
      have hk : ∀ y : Fin N → Bool, noiseKernel (N := N) 1 x y = if x = y then 1 else 0 := by
        intro y
        have hstep : ∀ i : Fin N,
            (if x i = y i then (1 + 1) / 2 else (1 - 1) / 2 : ℝ) = if x i = y i then 1 else 0 := by
          intro i
          split_ifs <;> norm_num
        have hprod : noiseKernel (N := N) 1 x y
            = ∏ i : Fin N, (if x i = y i then (1 : ℝ) else 0) := by
          unfold noiseKernel
          refine Finset.prod_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl ?_
          intro i _
          exact hstep i
        rw [hprod]
        by_cases h : x = y
        · subst h
          have h1 : (∏ i : Fin N, (if x i = x i then (1 : ℝ) else 0)) = 1 := by
            apply Finset.prod_eq_one
            intro i _
            simp
          rw [h1]
          simp
        · obtain ⟨i, hi⟩ : ∃ i : Fin N, x i ≠ y i := by
            by_contra hc
            push Not at hc
            exact h (funext (fun i => hc i))
          have hz : (∏ i : Fin N, (if x i = y i then (1 : ℝ) else 0)) = 0 := by
            rw [Finset.prod_eq_zero (s := (Finset.univ : Finset (Fin N)))
              (f := fun j => if x j = y j then (1 : ℝ) else 0) (Finset.mem_univ i) (by simp [hi])]
          rw [hz]
          simp [h]
      simp_rw [hk]
      have h3 := Finset.sum_eq_single_of_mem (s := (Finset.univ : Finset (Fin N → Bool)))
        (f := fun y => (if x = y then (1 : ℝ) else 0) * f y) x (Finset.mem_univ x)
        (fun y hy hne => by
          have hne' : x ≠ y := Ne.symm hne
          by_cases h : x = y
          · exact False.elim (absurd h hne')
          · simp [h])
      rw [h3]
      simp
    simp_rw [hop1]
    unfold expect
    have hF9 : ∀ t : ℝ, |t| ≤ 1 → F9 t ≤ F9 1 := by
      intro t ht
      have ht2 : (0 : ℝ) ≤ t ^ 2 := sq_nonneg t
      have ht2le : t ^ 2 ≤ 1 := by
        have h := mul_self_le_mul_self (abs_nonneg t) ht
        nlinarith [h, sq_abs t]
      have ht4le : t ^ 4 ≤ 1 := by nlinarith
      have ht6le : t ^ 6 ≤ 1 := by nlinarith
      have ht8le : t ^ 8 ≤ 1 := by nlinarith
      have hmain : F9 t ≤ 36 * 1 + 126 * 1 + 84 * 1 + 9 * 1 := by
        unfold F9
        nlinarith
      simpa [F9] using hmain
    have hle : (∑ x : Fin N → Bool, F9 (f x)) ≤ ∑ x : Fin N → Bool, F9 1 := by
      apply Finset.sum_le_sum
      intro x _
      exact hF9 (f x) (hbdd x)
    have hconst : (∑ x : Fin N → Bool, F9 1) = F9 1 * (2 : ℝ) ^ N := by
      have hcard : Fintype.card (Fin N → Bool) = 2 ^ N := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      calc (∑ x : Fin N → Bool, F9 1) = (Fintype.card (Fin N → Bool) : ℕ) • F9 1 := by
            rw [Finset.sum_const]
            simp
        _ = ((2 : ℕ) ^ N : ℝ) * F9 1 := by rw [hcard]; simp [nsmul_eq_mul]
        _ = F9 1 * (2 : ℝ) ^ N := by
          have hcast : ((2 : ℕ) ^ N : ℝ) = (2 : ℝ) ^ N := by norm_num
          rw [hcast]
          ring
    have hq : (∑ x : Fin N → Bool, F9 (f x)) / 2 ^ N
        ≤ (∑ x : Fin N → Bool, F9 1) / 2 ^ N :=
      div_le_div_of_nonneg_right hle (by positivity)
    rw [hconst] at hq
    have hdiv : F9 1 * (2 : ℝ) ^ N / 2 ^ N = F9 1 := by
      rw [div_eq_iff (by positivity : (2 : ℝ) ^ N ≠ 0)]
    rw [hdiv] at hq
    exact hq
