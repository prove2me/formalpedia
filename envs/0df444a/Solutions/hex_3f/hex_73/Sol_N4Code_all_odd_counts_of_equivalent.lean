-- Prove2me | solution 1 for N4Code.all_odd_counts_of_equivalent
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:49:39.540161+00:00
-- url     : https://prove2.me/submissions/733e6f3e-93d1-4c9f-ac6b-bac296875cde

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_d1.hex_3b.Thm_N4Code_count_356_perm_equiv

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n : ℕ} {C C' : Code n} (hC : IsLinear C) (hC' : IsLinear C')
    (h : Equivalent C C') :
    (Odd (count C 3) ∧ Odd (count C 5) ∧ Odd (count C 6)) →
      (Odd (count C' 3) ∧ Odd (count C' 5) ∧ Odd (count C' 6)) := by
  intro hall
  rcases count_356_perm_equiv hC hC' h with hp | hp | hp | hp | hp | hp
  · rcases hall with ⟨h3, h5, h6⟩
    have hc3 : count C 3 = count C' 3 := by simpa using congrArg Prod.fst hp
    have hc5 : count C 5 = count C' 5 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hp
    have hc6 : count C 6 = count C' 6 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hp
    constructor
    · rw [← hc3]; exact h3
    · constructor
      · rw [← hc5]; exact h5
      · rw [← hc6]; exact h6
  · rcases hall with ⟨h3, h5, h6⟩
    have hc5' : count C 3 = count C' 5 := by simpa using congrArg Prod.fst hp
    have hc3' : count C 5 = count C' 3 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hp
    have hc6' : count C 6 = count C' 6 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hp
    constructor
    · rw [← hc3']; exact h5
    · constructor
      · rw [← hc5']; exact h3
      · rw [← hc6']; exact h6
  · rcases hall with ⟨h3, h5, h6⟩
    have hc6' : count C 3 = count C' 6 := by simpa using congrArg Prod.fst hp
    have hc5' : count C 5 = count C' 5 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hp
    have hc3' : count C 6 = count C' 3 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hp
    constructor
    · rw [← hc3']; exact h6
    · constructor
      · rw [← hc5']; exact h5
      · rw [← hc6']; exact h3
  · rcases hall with ⟨h3, h5, h6⟩
    have hc5' : count C 3 = count C' 5 := by simpa using congrArg Prod.fst hp
    have hc6' : count C 5 = count C' 6 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hp
    have hc3' : count C 6 = count C' 3 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hp
    constructor
    · rw [← hc3']; exact h6
    · constructor
      · rw [← hc5']; exact h3
      · rw [← hc6']; exact h5
  · rcases hall with ⟨h3, h5, h6⟩
    have hc6' : count C 3 = count C' 6 := by simpa using congrArg Prod.fst hp
    have hc3' : count C 5 = count C' 3 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hp
    have hc5' : count C 6 = count C' 5 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hp
    constructor
    · rw [← hc3']; exact h5
    · constructor
      · rw [← hc5']; exact h6
      · rw [← hc6']; exact h3
  · rcases hall with ⟨h3, h5, h6⟩
    have hc3' : count C 3 = count C' 3 := by simpa using congrArg Prod.fst hp
    have hc6' : count C 5 = count C' 6 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hp
    have hc5' : count C 6 = count C' 5 := by simpa using congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hp
    constructor
    · rw [← hc3']; exact h3
    · constructor
      · rw [← hc5']; exact h6
      · rw [← hc6']; exact h5
end N4Code
