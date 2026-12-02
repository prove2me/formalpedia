-- Prove2me | solution 1 for PatternRangeCounting1593.RangeCounting.Supplement.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:06:20.237437+00:00
-- url     : https://prove2.me/submissions/269c5aa2-4443-4c7c-8b98-568417ec93bf

import Definitions.hex_57.hex_a2.Def_PatternRangeCounting1593_RangeCounting_Supplement_MatrixAccess
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Lean.Elab.Tactic.Omega


open scoped BigOperators

private theorem r9d9b_sum_fin_Iic {β : Type*} [AddCommMonoid β]
    {n : ℕ} (i : Fin n) (f : ℕ → β) :
    (∑ p ∈ Finset.Iic i, f (p : ℕ)) = ∑ p ∈ Finset.range ((i : ℕ) + 1), f p := by
  rw [Nat.range_succ_eq_Iic, ← Fin.finsetImage_val_Iic]
  exact (Finset.sum_image (fun _ _ _ _ h => Fin.val_injective h)).symm

private theorem r9d9b_double_telescope (F : ℕ → ℕ → ZMod 2) (i j : ℕ) :
    (∑ p ∈ Finset.range (i + 1), ∑ s ∈ Finset.range (j + 1),
      ((F (p + 1) (s + 1) - F p (s + 1)) - (F (p + 1) s - F p s))) =
        F (i + 1) (j + 1) - F 0 (j + 1) - (F (i + 1) 0 - F 0 0) := by
  calc
    _ = ∑ p ∈ Finset.range (i + 1),
        ((F (p + 1) (j + 1) - F p (j + 1)) - (F (p + 1) 0 - F p 0)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact Finset.sum_range_sub (fun s => F (p + 1) s - F p s) (j + 1)
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun p => F p (j + 1)),
        Finset.sum_range_sub (fun p => F p 0)]

private theorem r9d9b_xor_cast (a b : Bool) :
    (if Bool.xor a b then (1 : ZMod 2) else 0) =
      (if a then (1 : ZMod 2) else 0) - (if b then (1 : ZMod 2) else 0) := by
  cases a <;> cases b <;> decide

open PatternRangeCounting1593.RangeCounting.Supplement

private theorem r9d9b_four_xor_cast (a b c d : Bool) :
    (if xor (xor a b) (xor c d) then (1 : ZMod 2) else 0) =
      ((if a then (1 : ZMod 2) else 0) - (if b then (1 : ZMod 2) else 0)) -
      ((if c then (1 : ZMod 2) else 0) - (if d then (1 : ZMod 2) else 0)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem solution {r c : ℕ} (M : Matrix (Fin r) (Fin c) Bool) (i : Fin r) (j : Fin c) :
    (if M i j then (1 : ZMod 2) else 0) =
      ∑ p ∈ Finset.Iic i, ∑ s ∈ Finset.Iic j, (if xorDiff M p s then (1 : ZMod 2) else 0) := by
  let F : ℕ → ℕ → ZMod 2 := fun a b => if padded M a b then 1 else 0
  symm
  calc
    _ = ∑ p ∈ Finset.Iic i, ∑ s ∈ Finset.Iic j,
        ((F (p + 1) (s + 1) - F p (s + 1)) - (F (p + 1) s - F p s)) := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro s hs
      exact r9d9b_four_xor_cast (padded M (p + 1) (s + 1)) (padded M p (s + 1))
        (padded M (p + 1) s) (padded M p s)
    _ = ∑ p ∈ Finset.range ((i : ℕ) + 1), ∑ s ∈ Finset.Iic j,
        ((F (p + 1) (s + 1) - F p (s + 1)) - (F (p + 1) s - F p s)) :=
      r9d9b_sum_fin_Iic i (fun p => ∑ s ∈ Finset.Iic j,
        ((F (p + 1) (s + 1) - F p (s + 1)) - (F (p + 1) s - F p s)))
    _ = ∑ p ∈ Finset.range ((i : ℕ) + 1), ∑ s ∈ Finset.range ((j : ℕ) + 1),
        ((F (p + 1) (s + 1) - F p (s + 1)) - (F (p + 1) s - F p s)) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact r9d9b_sum_fin_Iic j (fun s =>
        ((F (p + 1) (s + 1) - F p (s + 1)) - (F (p + 1) s - F p s)))
    _ = F (i + 1) (j + 1) - F 0 (j + 1) - (F (i + 1) 0 - F 0 0) :=
      r9d9b_double_telescope F i j
    _ = _ := by
      simp [F, padded, Nat.succ_le_iff.mpr i.isLt, Nat.succ_le_iff.mpr j.isLt]

#print axioms solution
