-- Prove2me | solution 1 for N4Code.exists_goodWord_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:22:55.560615+00:00
-- url     : https://prove2.me/submissions/eb735948-6f1a-49e9-973f-7ae4f5fabf8a

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_d3.hex_44.Thm_N4Code_fiber_card_eq_count
import Theorems.hex_cf.hex_37.Thm_N4Code_onesOn_tupleWord
import Theorems.hex_76.hex_78.Thm_N4Code_pickSubset_card
import Theorems.hex_7a.hex_09.Thm_N4Code_pickSubset_mem
import Theorems.hex_c5.hex_70.Thm_N4Code_pickSubset_subset
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) (k : ℕ → ℕ) (t : Fin n)
    (ht : colVal (C t) = 1) (hk1 : 1 ≤ k 1)
    (hk : ∀ i ∈ Finset.Icc 0 15, k i ≤ count C i) :
    ∃ y : Word n, y t = true ∧ ∀ i ∈ Finset.Icc 0 15, w_i C i y = k i := by
  have hf1 : t ∈ fiber C 1 := by simp [fiber, ht]
  have hk1le : k 1 - 1 ≤ ((fiber C 1).erase t).card := by
    have h1' : (fiber C 1).card = count C 1 := fiber_card_eq_count C 1
    have hcard : ((fiber C 1).erase t).card = count C 1 - 1 := by
      rw [Finset.card_erase_of_mem hf1, h1']
    have hk1' : k 1 ≤ count C 1 := hk 1 (by simp)
    omega
  let g : Fin 16 → Finset (Fin n) := fun a =>
    if h1a : a.val = 1 then
      insert t (pickSubset ((fiber C 1).erase t) (k 1 - 1) hk1le)
    else
      pickSubset (fiber C a.val) (k a.val) (by
        have hle := hk a.val (by
          have : a.val ≤ 15 := Nat.le_of_lt_succ a.isLt
          simp [Finset.mem_Icc, this])
        rw [fiber_card_eq_count]
        exact hle)
  let y : Word n := tupleWord C g
  have hg1 : g ⟨1, by decide⟩ =
      insert t (pickSubset ((fiber C 1).erase t) (k 1 - 1) hk1le) := by
    simp [g]
  have hg : GoodTuplePred C k g := by
    intro a
    by_cases ha1 : a.val = 1
    · have hg' : g a = insert t (pickSubset ((fiber C 1).erase t) (k 1 - 1) hk1le) := by
        simp [g, ha1]
      rw [hg', ha1]
      rw [Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro u hu
        rw [Finset.mem_insert] at hu
        rcases hu with rfl | hu
        · exact hf1
        · have hsub := pickSubset_subset hk1le
          have : u ∈ (fiber C 1).erase t := hsub hu
          exact (Finset.mem_erase.mp this).2
      · have hPcard : (pickSubset ((fiber C 1).erase t) (k 1 - 1) hk1le).card = k 1 - 1 :=
          pickSubset_card hk1le
        have ht' : t ∉ pickSubset ((fiber C 1).erase t) (k 1 - 1) hk1le := by
          intro h
          have hsub := pickSubset_subset hk1le
          have : t ∈ (fiber C 1).erase t := hsub h
          exact (Finset.mem_erase.mp this).1 rfl
        rw [Finset.card_insert_of_notMem ht', hPcard]
        omega
    · have hg' : g a = pickSubset (fiber C a.val) (k a.val)
          (by
            have hle := hk a.val (by
              have : a.val ≤ 15 := Nat.le_of_lt_succ a.isLt
              simp [Finset.mem_Icc, this])
            rw [fiber_card_eq_count]
            exact hle) := by
        simp [g, ha1]
      rw [hg']
      exact pickSubset_mem
        (by
          have hle := hk a.val (by
            have : a.val ≤ 15 := Nat.le_of_lt_succ a.isLt
            simp [Finset.mem_Icc, this])
          rw [fiber_card_eq_count]
          exact hle)
  have hy1 : y t = true := by
    unfold y
    simp [tupleWord]
    have h : t ∈ g ⟨colVal (C t), Nat.lt_succ_of_le (colVal_le_15 (C t))⟩ := by
      have hg1' : g ⟨colVal (C t), Nat.lt_succ_of_le (colVal_le_15 (C t))⟩ =
          insert t (pickSubset ((fiber C 1).erase t) (k 1 - 1) hk1le) := by
        simpa [ht] using hg1
      rw [hg1']
      exact Finset.mem_insert_self t _
    exact h
  have hw : ∀ i ∈ Finset.Icc 0 15, w_i C i y = k i := by
    intro i hi
    have hi' : i < 16 := by
      have : i ≤ 15 := (Finset.mem_Icc.mp hi).2
      omega
    have hones := onesOn_tupleWord C k g hg hi
    rw [w_i_eq_card_onesOn]
    rw [hones]
    by_cases hi1 : i = 1
    · subst i
      rw [hg1]
      have hPcard : (pickSubset ((fiber C 1).erase t) (k 1 - 1) hk1le).card = k 1 - 1 :=
        pickSubset_card hk1le
      have ht' : t ∉ pickSubset ((fiber C 1).erase t) (k 1 - 1) hk1le := by
        intro h
        have hsub := pickSubset_subset hk1le
        have : t ∈ (fiber C 1).erase t := hsub h
        exact (Finset.mem_erase.mp this).1 rfl
      rw [Finset.card_insert_of_notMem ht', hPcard]
      omega
    · have hg' : g ⟨i, hi'⟩ = pickSubset (fiber C i) (k i)
          (by
            have hle := hk i hi
            rw [fiber_card_eq_count]
            exact hle) := by
        simp [g, hi1]
      rw [hg']
      exact pickSubset_card
        (by
          have hle := hk i hi
          rw [fiber_card_eq_count]
          exact hle)
  exact ⟨y, hy1, hw⟩
end N4Code
