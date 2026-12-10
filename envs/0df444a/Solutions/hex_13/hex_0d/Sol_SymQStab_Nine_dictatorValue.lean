-- Prove2me | solution 1 for SymQStab.Nine.dictatorValue
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T07:27:00.769519+00:00
-- url     : https://prove2.me/submissions/472eceae-47d1-4c13-a353-96fb70d1a63a

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_9b.hex_74.Thm_SymQStab_Expect_const
import Theorems.hex_34.hex_2f.Thm_SymQStab_Nine_f9Even

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsDictator f →
      expect (fun x => F9 (noiseOp ρ f x)) = F9 |ρ| := by
  intro N f ρ hdict
  have hT : ∀ (r : ℝ) (i : Fin N) (x : Fin N → Bool),
      noiseOp r (fun y => if y i then (1 : ℝ) else -1) x = r * (if x i then 1 else -1) := by
    intro r i x
    unfold noiseOp noiseKernel
    have hprod : ∀ y : Fin N → Bool,
        (∏ j, if x j = y j then (1 + r) / 2 else (1 - r) / 2) * (if y i then 1 else -1) =
          ∏ j, ((if x j = y j then (1 + r) / 2 else (1 - r) / 2) *
            if j = i then (if y j then 1 else -1) else 1) := by
      intro y
      rw [Finset.prod_mul_distrib]
      congr 1
      symm
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have h1 : ∏ j ∈ Finset.univ.erase i,
          (if j = i then (if y j then (1 : ℝ) else -1) else 1) = 1 := by
        apply Finset.prod_eq_one
        intro j hj
        simp [Finset.ne_of_mem_erase hj]
      rw [h1, mul_one]
    simp_rw [hprod]
    rw [← Fintype.prod_sum (fun j b =>
      (if x j = b then (1 + r) / 2 else (1 - r) / 2) *
        if j = i then (if b then 1 else -1) else 1)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : (∑ b : Bool, (if x i = b then (1 + r) / 2 else (1 - r) / 2) *
        if i = i then (if b then 1 else -1) else 1) = r * (if x i then 1 else -1) := by
      have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      cases x i <;> simp <;> ring
    have hrest : ∏ j ∈ Finset.univ.erase i,
        (∑ b : Bool, (if x j = b then (1 + r) / 2 else (1 - r) / 2) *
          if j = i then (if b then 1 else -1) else 1) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      have huniv : (Finset.univ : Finset Bool) = {true, false} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      cases x j <;> simp [hne] <;> ring
    rw [hi, hrest, mul_one]
  have hlin : ∀ (r : ℝ) (c : ℝ) (g : (Fin N → Bool) → ℝ) (x : Fin N → Bool),
      noiseOp r (fun y => c * g y) x = c * noiseOp r g x := by
    intro r c g x
    unfold noiseOp
    calc
      ∑ y, noiseKernel r x y * (c * g y) = ∑ y, c * (noiseKernel r x y * g y) := by
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = c * ∑ y, noiseKernel r x y * g y := by rw [Finset.mul_sum]
  have hF9abs : F9 |ρ| = F9 ρ := by
    rcases le_or_gt 0 ρ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, SymQStab.Nine.f9Even ρ]
  rcases hdict with ⟨i, hi | hi⟩
  · have hfeq : f = (fun y => if y i then (1 : ℝ) else -1) := by
      funext y
      have hh := hi y
      cases hy : y i with
      | false => simp [hy] at hh ⊢; exact hh
      | true => simp [hy] at hh ⊢; exact hh
    rw [hfeq]
    have hpoint : ∀ x, F9 (noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x) = F9 |ρ| := by
      intro x
      rw [hT ρ i x]
      cases hx : x i with
      | false =>
        have hrw : ρ * -1 = -ρ := by ring
        simp [hx, hrw]
        rw [SymQStab.Nine.f9Even ρ, hF9abs]
      | true =>
        have hrw : ρ * 1 = ρ := by ring
        simp [hx, hrw]
        rw [hF9abs]
    have hconst : (fun x => F9 (noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x)) =
        (fun _ => F9 |ρ|) := by
      funext x
      exact hpoint x
    rw [hconst]
    exact SymQStab.Expect.const N (F9 |ρ|)
  · have hfeq : f = (fun y => if y i then (-1 : ℝ) else 1) := by
      funext y
      have hh := hi y
      cases hy : y i with
      | false => simp [hy] at hh ⊢; exact hh
      | true => simp [hy] at hh ⊢; exact hh
    rw [hfeq]
    have hneg : ∀ (x : Fin N → Bool),
        noiseOp ρ (fun y => if y i then (-1 : ℝ) else 1) x =
          -noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x := by
      intro x
      have hfun : (fun y : Fin N → Bool => if y i then (-1 : ℝ) else 1) =
          (fun y : Fin N → Bool => (-1 : ℝ) * (if y i then (1 : ℝ) else -1)) := by
        funext y
        cases y i <;> simp <;> ring
      rw [hfun]
      have hz := hlin ρ (-1) (fun y => if y i then (1 : ℝ) else -1) x
      rw [hz]
      ring
    have hpoint : ∀ x, F9 (noiseOp ρ (fun y => if y i then (-1 : ℝ) else 1) x) = F9 |ρ| := by
      intro x
      rw [hneg x, hT ρ i x]
      cases hx : x i with
      | false =>
        have hrw : -(ρ * -1) = ρ := by ring
        simp [hx, hrw]
        rw [hF9abs]
      | true =>
        have hrw : -(ρ * 1) = -ρ := by ring
        simp [hx, hrw]
        rw [SymQStab.Nine.f9Even ρ, hF9abs]
    have hconst : (fun x => F9 (noiseOp ρ (fun y => if y i then (-1 : ℝ) else 1) x)) =
        (fun _ => F9 |ρ|) := by
      funext x
      exact hpoint x
    rw [hconst]
    exact SymQStab.Expect.const N (F9 |ρ|)
