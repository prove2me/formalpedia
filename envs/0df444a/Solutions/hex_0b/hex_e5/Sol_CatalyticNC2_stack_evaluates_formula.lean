-- Prove2me | solution 1 for CatalyticNC2.stack_evaluates_formula
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:28:23.583217+00:00
-- url     : https://prove2.me/submissions/9b4c9ff9-dafc-4cff-85e9-f0027733f3c1

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
open CatalyticNC2

namespace CatalyticNC2.Sol_stack

/-- The stack after all leaves below `n * 2 ^ r` have been read, restricted to the
entries of height at least `r`. -/
def stk (op : ℕ → ℕ → Bool → Bool → Bool) (leaf : ℕ → Bool) (r n : ℕ) : List Bool :=
  if _h : n = 0 then [] else
    (if n % 2 = 1 then [formulaValue op leaf r (n - 1)] else []) ++ stk op leaf (r + 1) (n / 2)
termination_by n
decreasing_by omega

variable (op : ℕ → ℕ → Bool → Bool → Bool) (leaf : ℕ → Bool)

theorem stk_zero (r : ℕ) : stk op leaf r 0 = [] := by
  rw [stk]; simp

theorem stk_even (r k : ℕ) : stk op leaf r (2 * k) = stk op leaf (r + 1) k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [Nat.mul_zero, stk_zero, stk_zero]
  · rw [stk, dif_neg (by omega), if_neg (by omega), List.nil_append,
      show 2 * k / 2 = k by omega]

theorem stk_odd (r k : ℕ) :
    stk op leaf r (2 * k + 1) = formulaValue op leaf r (2 * k) :: stk op leaf (r + 1) k := by
  rw [stk, dif_neg (by omega), if_pos (by omega), show (2 * k + 1) / 2 = k by omega,
    show 2 * k + 1 - 1 = 2 * k by omega]
  rfl

theorem pv_odd (k : ℕ) : padicValNat 2 (2 * k + 1) = 0 :=
  padicValNat.eq_zero_of_not_dvd (by omega)

theorem pv_even (k : ℕ) : padicValNat 2 (2 * k + 1 + 1) = padicValNat 2 (k + 1) + 1 := by
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, padicValNat.mul (by norm_num) (by omega),
    padicValNat.self (by norm_num)]
  ring

theorem combineUp_stk (i : ℕ) : ∀ n r, i / 2 ^ r = n →
    combineUp op i (padicValNat 2 (n + 1)) r (formulaValue op leaf r n) (stk op leaf r n) =
      stk op leaf r (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r h
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [pv_odd, combineUp, stk_odd, stk_even]
    · have hk : i / 2 ^ (r + 1) = k := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul, h]; omega
      rw [pv_even, stk_odd, combineUp, hk, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, stk_even]
      exact ih k (by omega) (r + 1) hk

theorem fold_eq : ∀ i, (List.range i).foldl (fun stack i => stackStep op i (leaf i) stack) [] =
    stk op leaf 0 i
  | 0 => by simp [stk_zero]
  | i + 1 => by
    rw [List.range_succ, List.foldl_append, fold_eq i]
    simp only [List.foldl_cons, List.foldl_nil]
    exact combineUp_stk op leaf i i 0 (by simp)

theorem stk_pow : ∀ j r, stk op leaf r (2 ^ j) = [formulaValue op leaf (r + j) 0]
  | 0, r => by
    rw [show (2 : ℕ) ^ 0 = 2 * 0 + 1 from rfl, stk_odd, stk_zero]; rfl
  | j + 1, r => by
    rw [pow_succ, mul_comm, stk_even, stk_pow j (r + 1), show r + 1 + j = r + (j + 1) by omega]

end CatalyticNC2.Sol_stack

theorem solution (op : ℕ → ℕ → Bool → Bool → Bool) (leaf : ℕ → Bool) (b : ℕ) :
    (List.range (2 ^ b)).foldl (fun stack i => stackStep op i (leaf i) stack) [] =
      [formulaValue op leaf b 0] := by
  rw [CatalyticNC2.Sol_stack.fold_eq, CatalyticNC2.Sol_stack.stk_pow, Nat.zero_add]
