-- Prove2me | Definitions.hex_80.hex_22.Def_N4Code_Linear
-- name    : N4Code_Linear
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T13:56:48.675866+00:00
-- url     : https://prove2.me/theorems/80226353-8697-43d3-a4a6-df6ed98e5ab0
-- title:
--   Linear
-- statement:
--   Definitions and structural lemmas for Linear, from Shenghao Yang, Yanyan Dong (shhyang/n4code_lean; see pinned Apache-2.0 LICENSE)'s pinned N4Code: optimal finite-length block codes of size four for binary symmetric channels development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/Linear.lean

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Theorems.hex_d3.hex_44.Thm_N4Code_fiber_card_eq_count
import Theorems.hex_e8.hex_a2.Thm_N4Code_sum_counts_eq_n

set_option autoImplicit true
namespace N4Code
set_option maxRecDepth 1000000
def gY1 {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) : Prop :=
  (dO y ≤ dP y ∧ dP y < dP (flipBit t y)) ∨
    (dO y ≤ dP (flipBit t y) ∧ dP (flipBit t y) ≤ dP y ∧
      dO (flipBit t y) ≤ dP (flipBit t y))
def gY2 {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) : Prop :=
  (dP y ≤ dP (flipBit t y) ∧ dP y < dO y) ∨
    (dP (flipBit t y) < dP y ∧ dP y ≤ dO y ∧ dP y ≤ dO (flipBit t y))
def gY3 {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) : Prop :=
  dP (flipBit t y) = dO (flipBit t y) ∧ dP (flipBit t y) < dP y ∧ dP y = dO y
def gY4 {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) : Prop :=
  dP y = dP (flipBit t y) ∧ dP (flipBit t y) = dO y ∧ dO y < dO (flipBit t y)
def gY5 {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) : Prop :=
  dP (flipBit t y) = dO y ∧ dO (flipBit t y) = dP y ∧ dO y < dO (flipBit t y)
noncomputable def gG1 {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n) : Word n := by
  classical
  exact if gY1 dO dP t y ∨ gY3 dO dP t y then y else flipBit t y
lemma gY13_closed {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n)
    (h1 : dO (flipBit t y) ≤ dO y + 1) (h2 : dO y ≤ dO (flipBit t y) + 1)
    (h3 : dP (flipBit t y) ≤ dP y + 1) (h4 : dP y ≤ dP (flipBit t y) + 1) :
    (gY1 dO dP t (flipBit t y) ∨ gY3 dO dP t (flipBit t y)) →
      (gY1 dO dP t y ∨ gY3 dO dP t y) := by
  intro hy
  rcases hy with hy | hy
  · rcases hy with hy | hy
    · have hOp_le_Pp : dO (flipBit t y) ≤ dP (flipBit t y) := hy.1
      have hPp_lt_P : dP (flipBit t y) < dP y := by
        simpa [flipBit_involutive] using hy.2
      by_cases h1 : dO y ≤ dP (flipBit t y)
      · exact Or.inl (Or.inr ⟨h1, le_of_lt hPp_lt_P, hOp_le_Pp⟩)
      · have hOp_eq_Pp : dO (flipBit t y) = dP (flipBit t y) := by omega
        have hP_eq_dO : dP y = dO y := by omega
        exact Or.inr ⟨hOp_eq_Pp.symm, hPp_lt_P, hP_eq_dO⟩
    · have hOp_le_P : dO (flipBit t y) ≤ dP y := by
        simpa [flipBit_involutive] using hy.1
      have hP_le_Pp : dP y ≤ dP (flipBit t y) := by
        simpa [flipBit_involutive] using hy.2.1
      have hO_le_P : dO y ≤ dP y := by
        simpa [flipBit_involutive] using hy.2.2
      by_cases h2 : dP y < dP (flipBit t y)
      · exact Or.inl (Or.inl ⟨hO_le_P, h2⟩)
      · have hP_eq_Pp : dP y = dP (flipBit t y) := le_antisymm hP_le_Pp (le_of_not_gt h2)
        exact Or.inl (Or.inr ⟨by rw [← hP_eq_Pp]; exact hO_le_P, by rw [hP_eq_Pp],
          by rw [← hP_eq_Pp]; exact hOp_le_P⟩)
  · rcases hy with ⟨h1, h2, h3⟩
    have hP_eq_O : dP y = dO y := by
      simpa [flipBit_involutive] using h1
    have hP_lt_Pp : dP y < dP (flipBit t y) := by
      simpa [flipBit_involutive] using h2
    have hPp_eq_Op : dP (flipBit t y) = dO (flipBit t y) := by
      simpa [flipBit_involutive] using h3
    exact Or.inl (Or.inl ⟨by rw [hP_eq_O], hP_lt_Pp⟩)
lemma gY13_complement_closed {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n) (y : Word n)
    (h1 : dO (flipBit t y) ≤ dO y + 1) (h2 : dO y ≤ dO (flipBit t y) + 1)
    (h3 : dP (flipBit t y) ≤ dP y + 1) (h4 : dP y ≤ dP (flipBit t y) + 1) :
    ¬ (gY1 dO dP t y ∨ gY3 dO dP t y) →
      ¬ (gY1 dO dP t (flipBit t y) ∨ gY3 dO dP t (flipBit t y)) := by
  intro hnot h
  exact hnot (gY13_closed dO dP t y h1 h2 h3 h4 h)
theorem gG1_bijective {n : ℕ} (dO dP : Word n → ℕ) (t : Fin n)
    (h1 : ∀ y : Word n, dO (flipBit t y) ≤ dO y + 1)
    (h2 : ∀ y : Word n, dO y ≤ dO (flipBit t y) + 1)
    (h3 : ∀ y : Word n, dP (flipBit t y) ≤ dP y + 1)
    (h4 : ∀ y : Word n, dP y ≤ dP (flipBit t y) + 1) :
    Function.Bijective (gG1 dO dP t) := by
  classical
  let h : Word n → Word n := fun z =>
    if gY1 dO dP t z ∨ gY3 dO dP t z then z else flipBit t z
  have hleft : ∀ y : Word n, h (gG1 dO dP t y) = y := by
    intro y
    by_cases hy : gY1 dO dP t y ∨ gY3 dO dP t y
    · simp [gG1, h, hy]
    · have hcl := gY13_complement_closed dO dP t y (h1 y) (h2 y) (h3 y) (h4 y) hy
      simp [gG1, h, hy, hcl, flipBit_involutive t y]
  have hright : ∀ z : Word n, gG1 dO dP t (h z) = z := by
    intro z
    by_cases hz : gY1 dO dP t z ∨ gY3 dO dP t z
    · simp [gG1, h, hz]
    · have hcl := gY13_complement_closed dO dP t z (h1 z) (h2 z) (h3 z) (h4 z) hz
      simp [gG1, h, hz, hcl, flipBit_involutive t z]
  refine ⟨?inj, ?surj⟩
  · intro a b hab
    rw [← hleft a, ← hleft b, hab]
  · intro z
    exact ⟨h z, hleft z⟩
def linO {n : ℕ} (C : Code n) (y : Word n) : ℕ :=
  min (dRow C ⟨0, by decide⟩ y) (dRow C ⟨3, by decide⟩ y)
def linP {n : ℕ} (C : Code n) (y : Word n) : ℕ :=
  min (dRow C ⟨1, by decide⟩ y) (dRow C ⟨2, by decide⟩ y)
def linOp {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) : ℕ := linO C (flipBit t y)
def linPp {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) : ℕ := linP C (flipBit t y)
abbrev linY1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) : Prop :=
  gY1 (linO C) (linP C) t y
abbrev linY2 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) : Prop :=
  gY2 (linO C) (linP C) t y
abbrev linY3 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) : Prop :=
  gY3 (linO C) (linP C) t y
abbrev linY4 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) : Prop :=
  gY4 (linO C) (linP C) t y
abbrev linY5 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) : Prop :=
  gY5 (linO C) (linP C) t y
noncomputable abbrev linG1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) : Word n :=
  gG1 (linO C) (linP C) t y
instance decLinY1 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    Decidable (linY1 C t y) := by
  unfold linY1 gY1
  infer_instance
instance decLinY2 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    Decidable (linY2 C t y) := by
  unfold linY2 gY2
  infer_instance
instance decLinY3 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    Decidable (linY3 C t y) := by
  unfold linY3 gY3
  infer_instance
instance decLinY4 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    Decidable (linY4 C t y) := by
  unfold linY4 gY4
  infer_instance
instance decLinY5 {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    Decidable (linY5 C t y) := by
  unfold linY5 gY5
  infer_instance
lemma min2_le_add_one {a b a' b' : ℕ} (h1 : a' ≤ a + 1) (h2 : b' ≤ b + 1) :
    min a' b' ≤ min a b + 1 := by
  calc
    min a' b' ≤ min (a + 1) (b + 1) := by
      apply le_min
      · exact le_trans (Nat.min_le_left _ _) h1
      · exact le_trans (Nat.min_le_right _ _) h2
    _ = min a b + 1 := by omega
lemma linO_flip_bounds {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    linO C (flipBit t y) ≤ linO C y + 1 ∧ linO C y ≤ linO C (flipBit t y) + 1 := by
  unfold linO
  constructor
  · apply min2_le_add_one
    · exact (dRow_flip_le_add_one C ⟨0, by decide⟩ t y).1
    · exact (dRow_flip_le_add_one C ⟨3, by decide⟩ t y).1
  · apply min2_le_add_one
    · exact (dRow_flip_le_add_one C ⟨0, by decide⟩ t y).2
    · exact (dRow_flip_le_add_one C ⟨3, by decide⟩ t y).2
lemma linP_flip_bounds {n : ℕ} (C : Code n) (t : Fin n) (y : Word n) :
    linP C (flipBit t y) ≤ linP C y + 1 ∧ linP C y ≤ linP C (flipBit t y) + 1 := by
  unfold linP
  constructor
  · apply min2_le_add_one
    · exact (dRow_flip_le_add_one C ⟨1, by decide⟩ t y).1
    · exact (dRow_flip_le_add_one C ⟨2, by decide⟩ t y).1
  · apply min2_le_add_one
    · exact (dRow_flip_le_add_one C ⟨1, by decide⟩ t y).2
    · exact (dRow_flip_le_add_one C ⟨2, by decide⟩ t y).2
theorem linG1_bijective {n : ℕ} (C : Code n) (t : Fin n) :
    Function.Bijective (linG1 C t) :=
  gG1_bijective (linO C) (linP C) t
    (fun y => (linO_flip_bounds C t y).1) (fun y => (linO_flip_bounds C t y).2)
    (fun y => (linP_flip_bounds C t y).1) (fun y => (linP_flip_bounds C t y).2)
noncomputable def linG1Equiv {n : ℕ} (C : Code n) (t : Fin n) : Word n ≃ Word n :=
  Equiv.ofBijective (linG1 C t) (linG1_bijective C t)
def linearWitness {n3 n5 n6 : ℕ} (a b c : ℕ) : Word (n3 + n5 + n6) :=
  fun u => u.val < a ∨ (n3 ≤ u.val ∧ u.val < n3 + b) ∨
    (n3 + n5 ≤ u.val ∧ u.val < n3 + n5 + c)
def linAlpha3 {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun y : Word n => linY3 C t y ∧ dCode C y = d).card
def linAlpha5 {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun y : Word n => linY5 C t y ∧ dCode C y = d).card
def linPsi {n : ℕ} (C : Code n) (t : Fin n) (d : ℕ) : ℤ :=
  (∑ i ∈ Finset.Icc 1 d, (linAlpha3 C t i : ℤ)) -
    ∑ i ∈ Finset.Icc 0 (d - 1), (linAlpha5 C t i : ℤ)
def flip35 {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) : Word (n3 + n5 + n6) :=
  fun t => if t.val < n3 + n5 then !(y t) else y t
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
lemma linear_count_sum_eq {n : ℕ} (C : Code n) (hlin : IsLinear C) (hz : count C 0 = 0) :
    count C 3 + count C 5 + count C 6 = n := by
  have htypes : ∀ t : Fin n, colVal (C t) = 3 ∨ colVal (C t) = 5 ∨ colVal (C t) = 6 := by
    intro t
    rcases hlin.1 t with h0 | h3 | h5 | h6
    · exact False.elim (by
        have hmem : t ∈ fiber C 0 := by simp [fiber, h0]
        have hpos : 0 < (fiber C 0).card := Finset.card_pos.mpr ⟨t, hmem⟩
        have hc : 0 < count C 0 := by rwa [← fiber_card_eq_count]
        omega)
    · exact Or.inl h3
    · exact Or.inr (Or.inl h5)
    · exact Or.inr (Or.inr h6)
  have hsum := sum_counts_eq_n C
  have hzeros : ∀ i : ℕ, i ∉ ({3, 5, 6} : Finset ℕ) → count C i = 0 := by
    intro i hi
    by_contra hc
    have hpos : 0 < count C i := Nat.pos_of_ne_zero hc
    have hpos' : 0 < (fiber C i).card := by
      rw [← fiber_card_eq_count] at hpos
      exact hpos
    rcases Finset.card_pos.mp hpos' with ⟨t, ht⟩
    have hci : colVal (C t) = i := (Finset.mem_filter.mp ht).2
    rcases htypes t with h3 | h5 | h6
    · simp [Finset.mem_insert, Finset.mem_singleton] at hi
      omega
    · simp [Finset.mem_insert, Finset.mem_singleton] at hi
      omega
    · simp [Finset.mem_insert, Finset.mem_singleton] at hi
      omega
  -- the sum over Icc 0 15 collapses to counts of 3, 5, 6
  have hsum' : (∑ i ∈ Finset.Icc 0 15, count C i) = count C 3 + count C 5 + count C 6 := by
    -- split out 3, 5, 6 and zero the rest
    have hspl : Finset.Icc 0 15 = ({3, 5, 6} : Finset ℕ) ∪ Finset.Icc 0 15 \ ({3, 5, 6} : Finset ℕ) := by
      ext i
      simp
    rw [hspl, Finset.sum_union]
    · have hrest : (∑ i ∈ Finset.Icc 0 15 \ ({3, 5, 6} : Finset ℕ), count C i) = 0 := by
        apply Finset.sum_eq_zero
        intro i hi
        exact hzeros i (Finset.mem_sdiff.mp hi).2
      rw [hrest, add_zero]
      simp
      omega
    · intro i hi hiB x hx
      -- disjoint
      have hxB : x ∈ Finset.Icc 0 15 \ ({3, 5, 6} : Finset ℕ) := hiB hx
      simpa using (Finset.mem_sdiff.mp hxB).2 (hi hx)
  omega
def linCode {n : ℕ} (a b c : ℕ) (h : a + b + c = n) : Code n :=
  cast (congrArg Code h) (linearCode a b c)
def col356 (i : ℕ) : Column := if i = 3 then col3 else if i = 5 then col5 else col6
def actType (ρ : Equiv (Fin 4) (Fin 4)) (b : Bool) (i : ℕ) : ℕ :=
  colVal (rowPermute ρ (if b then flipCol (col356 i) else col356 i))
end N4Code


