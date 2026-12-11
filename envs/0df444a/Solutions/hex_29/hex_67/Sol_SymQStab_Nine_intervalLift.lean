-- Prove2me | solution 1 for SymQStab.Nine.intervalLift
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T03:27:50.923273+00:00
-- url     : https://prove2.me/submissions/466019a3-3e7d-4133-be9f-20c42a3c330e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Theorems.hex_d2.hex_9d.Thm_SymQStab_Kernel_noiseOpZero
import Theorems.hex_4f.hex_1c.Thm_SymQStab_Kernel_noiseOpOne
import Theorems.hex_1a.hex_5b.Thm_SymQStab_Kernel_noiseOpNegOne
import Theorems.hex_4e.hex_31.Thm_SymQStab_Nine_f9Bridge
import Theorems.hex_f6.hex_ed.Thm_SymQStab_Nine_booleanStrict
import Theorems.hex_68.hex_8a.Thm_SymQStab_Nine_intervalInterpolation

open SymQStab.Spec (expect IsBalanced IsBoolean IsBounded IsDictator noiseKernel noiseOp D deficit Sq F9 h2 HalfEndpointOne HalfHighRhoBoolean HalfHighRhoBooleanEq HalfHighRhoBounded HalfHighRhoBoundedEq HalfFullBoolean HalfFullBooleanEq HalfFullBounded HalfFullBoundedEq BalancedCKBounded BalancedCKBoundedEq QHalfToOneBounded QHalfToOneBoundedEq QOneToTwoBounded QOneToTwoBoundedEq Q9AtNineBoolean Q9AtNineBounded Q9AtNineBoundedEq Q9Interval29Boolean Q9Interval19Boolean Q9Interval19Bounded Q9Interval19BoundedEq)
open SymQStab.Structure (IsMonotone chi fc W1 R_old R_star DictatorInequality EqualityOnlyDictators HalfOrderQuarter HalfOrderQuarterEquality HalfOrderOld HalfOrderOldEquality HalfOrderStar HalfOrderStarEquality MonotoneQ9Strict MonotoneSlabStrict Q9Slabs SlabCover SlabTransitivity InteriorStrict ExteriorStrict)

private lemma Sq_neg (q t : ℝ) : Sq q (-t) = Sq q t := by
  unfold Sq; ring

private lemma noiseOp_coord {N : ℕ} (ρ : ℝ) (i : Fin N) (x : Fin N → Bool) :
    noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x = if x i then ρ else -ρ := by
  unfold noiseOp noiseKernel
  have hterm : ∀ y : Fin N → Bool,
      (∏ j, if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y i then (1 : ℝ) else -1) =
      ∏ j, (if j = i then (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y j then (1 : ℝ) else -1)
            else (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2)) := by
    intro y
    rw [← Finset.mul_prod_erase Finset.univ (fun j => if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2)
      (Finset.mem_univ i)]
    symm
    rw [← Finset.mul_prod_erase Finset.univ
      (fun j => if j = i then (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y j then (1 : ℝ) else -1)
                else (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2))
      (Finset.mem_univ i)]
    simp only [↓reduceIte]
    have hrest : (∏ j ∈ Finset.univ.erase i,
        if j = i then (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) * (if y j then (1 : ℝ) else -1)
        else (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2)) =
        ∏ j ∈ Finset.univ.erase i, (if x j = y j then (1 + ρ) / 2 else (1 - ρ) / 2) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1]
    rw [hrest]
    ring
  simp_rw [hterm]
  have hps := (Fintype.prod_sum (fun (j : Fin N) (b : Bool) =>
    if j = i then (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2) * (if b then (1 : ℝ) else -1)
    else (if x j = b then (1 + ρ) / 2 else (1 - ρ) / 2))).symm
  rw [hps]
  rw [Finset.prod_eq_single i]
  · simp only [↓reduceIte, Fintype.sum_bool]
    cases x i <;> simp <;> ring
  · intro j _ hji
    simp only [hji, ↓reduceIte, Fintype.sum_bool]
    cases x j <;> simp <;> ring
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma dictator_Sq_value {N : ℕ} {f : (Fin N → Bool) → ℝ} (q ρ : ℝ) (hdict : IsDictator f) :
    expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| := by
  rcases hdict with ⟨i, hi | hi⟩
  · have hf : f = fun y => if y i then (1 : ℝ) else -1 := funext hi
    rw [hf]
    have hop : ∀ x, Sq q (noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x) = Sq q |ρ| := by
      intro x
      rw [noiseOp_coord ρ i x]
      rcases le_or_gt 0 ρ with h | h
      · rw [abs_of_nonneg h]; cases x i <;> simp [Sq_neg]
      · rw [abs_of_neg h]; cases x i <;> simp [Sq_neg]
    unfold expect
    simp only [hop, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast; field_simp
  · have hf : f = fun y => -(if y i then (1 : ℝ) else -1) := by
      ext y; rw [hi y]; cases y i <;> norm_num
    rw [hf]
    have hop : ∀ x, noiseOp ρ (fun y => -(if y i then (1 : ℝ) else -1)) x =
        -(noiseOp ρ (fun y => if y i then (1 : ℝ) else -1) x) := by
      intro x; unfold noiseOp; simp [Finset.sum_neg_distrib]
    have hsq : ∀ x, Sq q (noiseOp ρ (fun y => -(if y i then (1 : ℝ) else -1)) x) = Sq q |ρ| := by
      intro x
      rw [hop x, Sq_neg, noiseOp_coord ρ i x]
      rcases le_or_gt 0 ρ with h | h
      · rw [abs_of_nonneg h]; cases x i <;> simp [Sq_neg]
      · rw [abs_of_neg h]; cases x i <;> simp [Sq_neg]
    unfold expect
    simp only [hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast; field_simp

private lemma expect_Sq_abs_rho {N : ℕ} (q : ℝ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ) :
    expect (fun x => Sq q (noiseOp ρ f x)) = expect (fun x => Sq q (noiseOp |ρ| f x)) := by
  have hker : ∀ x y : Fin N → Bool, noiseKernel (-ρ) x y = noiseKernel ρ (fun i => !x i) y := by
    intro x y; unfold noiseKernel
    refine Finset.prod_congr rfl fun i _ => ?_
    cases hx : x i <;> cases hy : y i <;> simp [hx, hy] <;> ring
  have hop : ∀ x : Fin N → Bool, noiseOp (-ρ) f x = noiseOp ρ f (fun i => !x i) := by
    intro x; unfold noiseOp; exact Finset.sum_congr rfl fun y _ => by rw [hker]
  have hneg : expect (fun x => Sq q (noiseOp (-ρ) f x)) = expect (fun x => Sq q (noiseOp ρ f x)) := by
    unfold expect
    have hsum : (∑ x : Fin N → Bool, Sq q (noiseOp (-ρ) f x)) =
        ∑ x : Fin N → Bool, Sq q (noiseOp ρ f (fun i => !x i)) :=
      Finset.sum_congr rfl fun x _ => by rw [hop x]
    rw [hsum]
    let e : (Fin N → Bool) ≃ (Fin N → Bool) :=
      { toFun := fun x i => !x i, invFun := fun x i => !x i,
        left_inv := fun x => by ext i; simp, right_inv := fun x => by ext i; simp }
    congr 1; exact Fintype.sum_equiv e (fun x => Sq q (noiseOp ρ f (e x))) (fun x => Sq q (noiseOp ρ f x)) (fun _ => rfl)
  rcases le_or_gt 0 ρ with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, hneg]

theorem solution :
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => Sq 9 (noiseOp ρ f x)) ≤ Sq 9 |ρ|) →
    (∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
      IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|) := by
  intro _h9 N f ρ q hbal hbool hρ hq1 hq9
  rcases eq_or_lt_of_le hq1 with hq_eq | hq_lt
  · subst hq_eq
    have hsq1 : ∀ t : ℝ, Sq 1 t = 1 := fun t => by unfold Sq; norm_num; ring
    unfold expect
    simp only [hsq1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    push_cast; rw [div_self h2N]
  · rcases eq_or_lt_of_le (abs_nonneg ρ) with h0 | hρ_pos
    · rw [← h0]
      have hρ0 : ρ = 0 := abs_eq_zero.mp h0.symm
      subst hρ0
      have hop0 : ∀ x, noiseOp 0 f x = 0 := fun x => by
        rw [SymQStab.Kernel.noiseOpZero]
        have hb : ∑ y, f y = 0 := hbal
        simp [hb]
      unfold expect
      simp only [hop0, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, nsmul_eq_mul]
      have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
      push_cast; field_simp; rfl
    · rcases eq_or_lt_of_le hρ with h1 | hρ_lt1
      · rw [h1, expect_Sq_abs_rho, h1]
        have hop1 : ∀ x, noiseOp 1 f x = f x := fun x => SymQStab.Kernel.noiseOpOne N f x
        have hsq1 : ∀ x, Sq q (noiseOp 1 f x) = Sq q 1 := by
          intro x; rw [hop1 x]
          rcases hbool x with h | h <;> simp [h, Sq_neg]
        unfold expect
        simp only [hsq1, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
            Fintype.card_fin, nsmul_eq_mul]
        have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
        push_cast; field_simp; rfl
      · by_cases hdict : IsDictator f
        · exact (dictator_Sq_value q ρ hdict).le
        · rw [expect_Sq_abs_rho]
          have hf9 := SymQStab.Nine.booleanStrict N f |ρ| hbal hbool hdict hρ_pos hρ_lt1
          have hlhs : 256 * expect (fun x => Sq 9 (noiseOp |ρ| f x)) - 1 =
              expect (fun x => F9 (noiseOp |ρ| f x)) := by
            unfold expect
            have hsum : ∑ x, F9 (noiseOp |ρ| f x) = ∑ x, (256 * Sq 9 (noiseOp |ρ| f x) - 1) :=
              Finset.sum_congr rfl fun x _ => (SymQStab.Nine.f9Bridge _).symm
            rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one]
            have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
            push_cast; field_simp
          have hrhs : 256 * Sq 9 |ρ| - 1 = F9 |ρ| := SymQStab.Nine.f9Bridge |ρ|
          have h9 : expect (fun x => Sq 9 (noiseOp |ρ| f x)) < Sq 9 |ρ| := by linarith
          exact (SymQStab.Nine.intervalInterpolation N f |ρ| hbal hbool hdict hρ_pos hρ_lt1 h9 q hq_lt hq9).le
