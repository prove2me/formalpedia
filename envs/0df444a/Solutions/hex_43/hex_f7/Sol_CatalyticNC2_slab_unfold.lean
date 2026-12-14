-- Prove2me | solution 1 for CatalyticNC2.slab_unfold
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T08:28:22.918728+00:00
-- url     : https://prove2.me/submissions/0897971c-7a8b-44e2-91b2-42f6137ba24b

import Mathlib
import Definitions.hex_13.hex_1d.Def_CatalyticNC2_Circuit
import Definitions.hex_f4.hex_44.Def_CatalyticNC2_Rounds
import Definitions.hex_81.hex_5f.Def_CatalyticNC2_Slab
open CatalyticNC2

namespace CatalyticNC2.Sol_slab_unfold

theorem slabGate_op (C : Circuit) (k v m : ℕ) (f : Bool → Bool → Bool) (l r : ℕ)
    (h : C[slabGate C k v m]? = some (.op f l r)) :
    slabGate C (k + 1) v (2 * m) = l ∧ slabGate C (k + 1) v (2 * m + 1) = r := by
  have e1 : 2 * m / 2 = m := by omega
  have e2 : (2 * m + 1) / 2 = m := by omega
  have e3 : 2 * m % 2 = 0 := by omega
  constructor
  · rw [slabGate, e1, h]; simp [e3]
  · rw [slabGate, e2, h]; simp

theorem slabGate_nop (C : Circuit) (k v m : ℕ)
    (h : ∀ f l r, C[slabGate C k v m]? ≠ some (.op f l r)) :
    slabGate C (k + 1) v (2 * m) = slabGate C k v m ∧
      slabGate C (k + 1) v (2 * m + 1) = slabGate C k v m := by
  have e1 : 2 * m / 2 = m := by omega
  have e2 : (2 * m + 1) / 2 = m := by omega
  constructor
  · rw [slabGate, e1]
    split
    · next heq => exact absurd heq (h _ _ _)
    · rfl
  · rw [slabGate, e2]
    split
    · next heq => exact absurd heq (h _ _ _)
    · rfl

theorem aux (C : Circuit) (x : List Bool) (t b v : ℕ) :
    ∀ j, j ≤ b → ∀ m,
      formulaValue (slabOp C x b v) (fun i => C.round x t (slabGate C b v i)) j m =
        C.round x (t + j) (slabGate C (b - j) v m) := by
  intro j
  induction j with
  | zero => intro _ m; simp [formulaValue]
  | succ j ih =>
    intro hj m
    have hk : b - j = (b - (j + 1)) + 1 := by omega
    rw [formulaValue, ih (by omega) (2 * m), ih (by omega) (2 * m + 1), hk]
    rw [show t + (j + 1) = (t + j) + 1 from rfl, Circuit.round]
    unfold slabOp
    rcases h : C[slabGate C (b - (j + 1)) v m]? with _ | (i | c | ⟨f, l, r⟩)
    · obtain ⟨e1, e2⟩ := slabGate_nop C (b - (j + 1)) v m (by simp [h])
      simp
    · obtain ⟨e1, e2⟩ := slabGate_nop C (b - (j + 1)) v m (by simp [h])
      simp
    · obtain ⟨e1, e2⟩ := slabGate_nop C (b - (j + 1)) v m (by simp [h])
      simp
    · obtain ⟨e1, e2⟩ := slabGate_op C (b - (j + 1)) v m f l r h
      rw [e1, e2]

end CatalyticNC2.Sol_slab_unfold

theorem solution (C : Circuit) (x : List Bool) (t b v : ℕ) :
    C.round x (t + b) v =
      formulaValue (slabOp C x b v) (fun i => C.round x t (slabGate C b v i)) b 0 := by
  rw [CatalyticNC2.Sol_slab_unfold.aux C x t b v b le_rfl 0, Nat.sub_self]
  rfl
