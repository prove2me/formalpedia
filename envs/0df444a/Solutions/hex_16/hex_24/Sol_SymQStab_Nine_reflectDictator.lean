-- Prove2me | solution 1 for SymQStab.Nine.reflectDictator
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T07:18:13.015047+00:00
-- url     : https://prove2.me/submissions/02469058-37be-4404-9fc3-b91386a506b2

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    ∀ (N : ℕ) (f g : (Fin N → Bool) → ℝ) (m : Fin N → Bool),
      (∀ x, g x = f (fun y => Bool.xor (x y) (m y))) →
      IsDictator g → IsDictator f := by
  intro N f g m hg hgd
  have hdouble : ∀ (x : Fin N → Bool),
      (fun y => Bool.xor (Bool.xor (x y) (m y)) (m y)) = x := by
    intro x
    funext y
    simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  have hval : ∀ (x : Fin N → Bool), f x = g (fun y => Bool.xor (x y) (m y)) := by
    intro x
    have hg1 := hg (fun y => Bool.xor (x y) (m y))
    have hd := hdouble x
    rw [hd] at hg1
    exact hg1.symm
  rcases hgd with ⟨i, hi | hi⟩
  · cases hm : m i with
    | false =>
        refine ⟨i, Or.inl ?_⟩
        intro x
        have h1 := hi (fun y => Bool.xor (x y) (m y))
        have h2 := hval x
        rw [h2, h1]
        cases hx : x i <;> simp [hx, hm]
    | true =>
        refine ⟨i, Or.inr ?_⟩
        intro x
        have h1 := hi (fun y => Bool.xor (x y) (m y))
        have h2 := hval x
        rw [h2, h1]
        cases hx : x i <;> simp [hx, hm]
  · cases hm : m i with
    | false =>
        refine ⟨i, Or.inr ?_⟩
        intro x
        have h1 := hi (fun y => Bool.xor (x y) (m y))
        have h2 := hval x
        rw [h2, h1]
        cases hx : x i <;> simp [hx, hm]
    | true =>
        refine ⟨i, Or.inl ?_⟩
        intro x
        have h1 := hi (fun y => Bool.xor (x y) (m y))
        have h2 := hval x
        rw [h2, h1]
        cases hx : x i <;> simp [hx, hm]
