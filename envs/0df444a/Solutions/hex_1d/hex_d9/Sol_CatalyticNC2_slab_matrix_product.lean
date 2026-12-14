-- Prove2me | solution 1 for CatalyticNC2.slab_matrix_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:28:24.349042+00:00
-- url     : https://prove2.me/submissions/889e7ec5-a040-4d5c-8620-117757118090

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
open CatalyticNC2

namespace CatalyticNC2.Sol_matrix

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


theorem stk_length_le : ∀ b r n, n < 2 ^ b → (stk op leaf r n).length ≤ b
  | 0, r, n, h => by
    have : n = 0 := by simpa using h
    subst this; rw [stk_zero]; simp
  | b + 1, r, n, h => by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [stk_even]
      have := stk_length_le b (r + 1) k (by rw [pow_succ] at h; omega)
      omega
    · rw [stk_odd, List.length_cons]
      have := stk_length_le b (r + 1) k (by rw [pow_succ] at h; omega)
      omega

theorem stk_length : ∀ n r, (stk op leaf r n).length = (Nat.digits 2 n).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro r
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · rw [Nat.mul_zero, stk_zero]; simp
      · rw [stk_even, ih k (by omega), Nat.digits_def' (b := 2) (n := 2 * k) (by norm_num) (by omega),
          show 2 * k % 2 = 0 by omega, show 2 * k / 2 = k by omega]
        simp
    · rw [stk_odd, List.length_cons, ih k (by omega),
        Nat.digits_def' (b := 2) (n := 2 * k + 1) (by norm_num) (by omega),
        show (2 * k + 1) % 2 = 1 by omega, show (2 * k + 1) / 2 = k by omega]
      simp [add_comm]

theorem unpad_pad (b i : ℕ) (st : List Bool) (h1 : st.length = (Nat.digits 2 i).sum)
    (h2 : st.length ≤ b) : unpadStack i (padStack b st) = st := by
  unfold unpadStack padStack
  rw [← h1]
  have key : (List.ofFn fun k : Fin b => st.reverse.getD k.val false).take st.length =
      st.reverse := by
    apply List.ext_getElem
    · simp; omega
    · intro n hn1 hn2
      simp at hn2
      simp [hn2]
  rw [key, List.reverse_reverse]

theorem prod_apply (b : ℕ) : ∀ (l : List ℕ) (u v : Fin b → Bool),
    ((l.map fun i => slabMatrix op b i (leaf i)).prod) u v =
      if l.foldl (fun s i => slabTransition op b i (leaf i) s) u = v then 1 else 0
  | [], u, v => by
    by_cases h : u = v <;> simp [h]
  | i :: l, u, v => by
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply, List.foldl_cons,
      Finset.sum_eq_single (slabTransition op b i (leaf i) u)]
    · rw [prod_apply b l]; simp [slabMatrix]
    · intro x _ hx; simp [slabMatrix, Ne.symm hx]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem step_eq (i : ℕ) : stackStep op i (leaf i) (stk op leaf 0 i) = stk op leaf 0 (i + 1) :=
  combineUp_stk op leaf i i 0 (by simp)

theorem fold_state (b : ℕ) : ∀ i, i ≤ 2 ^ b →
    (List.range i).foldl (fun s i => slabTransition op b i (leaf i) s) (fun _ => false) =
      padStack b (stk op leaf 0 i)
  | 0, _ => by
    rw [stk_zero]; funext k; simp [padStack]
  | i + 1, h => by
    rw [List.range_succ, List.foldl_append, fold_state b i (by omega)]
    simp only [List.foldl_cons, List.foldl_nil]
    unfold slabTransition
    rw [unpad_pad b i _ (stk_length op leaf i 0) (stk_length_le op leaf b 0 i (by omega)),
      step_eq]

theorem pad_single (b : ℕ) (hb : 1 ≤ b) (val : Bool) :
    (padStack b [val] = fun k : Fin b => decide (k.val = 0)) ↔ val = true := by
  constructor
  · intro h
    have := congrFun h ⟨0, hb⟩
    simpa [padStack] using this
  · rintro rfl
    funext k
    rcases k with ⟨k, hk⟩
    cases k with
    | zero => simp [padStack]
    | succ k => simp [padStack]

end CatalyticNC2.Sol_matrix

open CatalyticNC2.Sol_matrix in
theorem solution (op : ℕ → ℕ → Bool → Bool → Bool) (leaf : ℕ → Bool) (b : ℕ)
    (hb : 1 ≤ b) :
    ((List.range (2 ^ b)).map fun i => slabMatrix op b i (leaf i)).prod
        (fun _ => false) (fun k => decide (k.val = 0)) =
      if formulaValue op leaf b 0 then 1 else 0 := by
  rw [prod_apply, fold_state op leaf b _ le_rfl, stk_pow, Nat.zero_add]
  simp only [pad_single b hb]
