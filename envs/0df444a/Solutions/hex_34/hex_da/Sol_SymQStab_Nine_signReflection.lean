-- Prove2me | solution 1 for SymQStab.Nine.signReflection
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-10T07:22:17.228422+00:00
-- url     : https://prove2.me/submissions/ff10c5cf-b56b-41c4-9f01-46e014de1810

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_6a.hex_94.Thm_SymQStab_Expect_cubeNegate
import Theorems.hex_84.hex_55.Thm_SymQStab_Expect_sub
import Theorems.hex_ff.hex_90.Thm_SymQStab_Expect_smul
import Theorems.hex_9b.hex_74.Thm_SymQStab_Expect_const
import Theorems.hex_4e.hex_31.Thm_SymQStab_Nine_f9Bridge

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

theorem solution :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBounded f →
      expect (fun x => F9 (noiseOp (-ρ) f x)) ≤ F9 |ρ|) := by
  intro H
  intro N f ρ hbal hbd
  have hkern : ∀ (r : ℝ) (a b : Bool),
      (if a = b then (1 + -r) / 2 else (1 - -r) / 2) =
        (if Bool.not a = b then (1 + r) / 2 else (1 - r) / 2) := by
    intro r a b
    cases a <;> cases b <;> simp <;> ring
  have hker : ∀ (r : ℝ) (x y : Fin N → Bool),
      noiseKernel (-r) x y = noiseKernel r (fun i => Bool.not (x i)) y := by
    intro r x y
    unfold noiseKernel
    apply Finset.prod_congr rfl
    intro i _
    have hh := hkern r (x i) (y i)
    simpa using hh
  have hneg : ∀ (r : ℝ) (x : Fin N → Bool),
      noiseOp (-r) f x = noiseOp r f (fun i => Bool.not (x i)) := by
    intro r x
    unfold noiseOp
    apply Finset.sum_congr rfl
    intro y _
    rw [hker r x y]
  have hF9 : ∀ (r : ℝ),
      expect (fun x => F9 (noiseOp r f x)) =
        256 * expect (fun x => Sq 9 (noiseOp r f x)) - 1 := by
    intro r
    have hfun : (fun x => F9 (noiseOp r f x)) =
        (fun x => 256 * Sq 9 (noiseOp r f x) - 1) := by
      funext x
      exact (SymQStab.Nine.f9Bridge (noiseOp r f x)).symm
    rw [hfun]
    have hsub : expect (fun x => 256 * Sq 9 (noiseOp r f x) - 1) =
        expect (fun x => 256 * Sq 9 (noiseOp r f x)) - expect (fun _ : Fin N → Bool => (1 : ℝ)) :=
      SymQStab.Expect.sub N (fun x => 256 * Sq 9 (noiseOp r f x)) (fun _ => (1 : ℝ))
    rw [hsub]
    have hsm : expect (fun x => 256 * Sq 9 (noiseOp r f x)) =
        256 * expect (fun x => Sq 9 (noiseOp r f x)) :=
      SymQStab.Expect.smul N (256 : ℝ) (fun x => Sq 9 (noiseOp r f x))
    rw [hsm]
    have hc : expect (fun _ : Fin N → Bool => (1 : ℝ)) = (1 : ℝ) :=
      SymQStab.Expect.const N (1 : ℝ)
    rw [hc]
  have hsq : ∀ (r : ℝ),
      expect (fun x => Sq 9 (noiseOp (-r) f x)) = expect (fun x => Sq 9 (noiseOp r f x)) := by
    intro r
    have hpt : (fun x => Sq 9 (noiseOp (-r) f x)) =
        (fun x => Sq 9 (noiseOp r f (fun i => Bool.not (x i)))) := by
      funext x
      rw [hneg r x]
    rw [hpt]
    exact SymQStab.Expect.cubeNegate N (fun x => Sq 9 (noiseOp r f x))
  have hsym : ∀ (r : ℝ),
      expect (fun x => F9 (noiseOp (-r) f x)) = expect (fun x => F9 (noiseOp r f x)) := by
    intro r
    have h1 := hF9 (-r)
    have h2 := hF9 r
    have h3 := hsq r
    rw [h1, h2, h3]
  have habs : ∀ (r : ℝ),
      expect (fun x => F9 (noiseOp (-r) f x)) = expect (fun x => F9 (noiseOp |r| f x)) := by
    intro r
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr]
      exact hsym r
    · rw [abs_of_neg hr]
  rw [habs ρ]
  have hH := H N f |ρ| hbal hbd
  rwa [abs_abs] at hH
