-- Prove2me | solution 1 for SymQStab.Nine.intervalLiftStrict
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:09:26.202808+00:00
-- url     : https://prove2.me/submissions/09bdb999-988d-42d6-afed-5a0530a81caa
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_d1.hex_03.Thm_SymQStab_Nine_absRhoSymmetry
import Theorems.hex_68.hex_8a.Thm_SymQStab_Nine_intervalInterpolation

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private lemma expect_Sq_abs_rho {N : ℕ} (q : ℝ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ) :
    expect (fun x => Sq q (noiseOp ρ f x)) = expect (fun x => Sq q (noiseOp |ρ| f x)) := by
  have hker : ∀ x y : Fin N → Bool, noiseKernel (-ρ) x y = noiseKernel ρ (fun i => !x i) y := by
    intro x y
    unfold noiseKernel
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] <;> ring
  have hop : ∀ x : Fin N → Bool, noiseOp (-ρ) f x = noiseOp ρ f (fun i => !x i) := by
    intro x
    unfold noiseOp
    refine Finset.sum_congr rfl fun y _ => by rw [hker]
  have hneg : expect (fun x => Sq q (noiseOp (-ρ) f x)) = expect (fun x => Sq q (noiseOp ρ f x)) := by
    unfold expect
    have hsum : ∑ x : Fin N → Bool, Sq q (noiseOp (-ρ) f x) =
        ∑ x : Fin N → Bool, Sq q (noiseOp ρ f x) := by
      have heq : ∑ x : Fin N → Bool, Sq q (noiseOp (-ρ) f x) =
          ∑ x : Fin N → Bool, Sq q (noiseOp ρ f (fun i => !x i)) :=
        Finset.sum_congr rfl fun x _ => by rw [hop x]
      rw [heq]
      let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
        { toFun := fun x i => !x i
          invFun := fun x i => !x i
          left_inv := fun x => by ext i; simp
          right_inv := fun x => by ext i; simp }
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    rw [hsum]
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, hneg]

theorem solution :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < |ρ| → |ρ| < 1 →
      expect (fun x => Sq 9 (noiseOp ρ f x)) < Sq 9 |ρ|) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
      IsBalanced f → IsBoolean f → ¬ IsDictator f → 0 < |ρ| → |ρ| < 1 → 1 < q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) < Sq q |ρ|) := by
  intro h9 N f ρ q hbal hbool hndict hρ_pos hρ_lt hq1 hq9
  have h9abs : expect (fun x => Sq 9 (noiseOp |ρ| f x)) < Sq 9 |ρ| := by
    rw [← expect_Sq_abs_rho]
    exact h9 N f ρ hbal hbool hndict hρ_pos hρ_lt
  have hqabs := SymQStab.Nine.intervalInterpolation N f |ρ| hbal hbool hndict hρ_pos hρ_lt h9abs q hq1 hq9
  rw [expect_Sq_abs_rho]
  exact hqabs
