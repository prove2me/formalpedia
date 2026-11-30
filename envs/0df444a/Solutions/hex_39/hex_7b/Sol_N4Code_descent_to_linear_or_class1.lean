-- Prove2me | solution 1 for N4Code.descent_to_linear_or_class1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:38.937563+00:00
-- url     : https://prove2.me/submissions/91fe200a-9b5d-424a-ae3e-c778fe27d6c6

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Theorems.hex_8e.hex_6b.Thm_N4Code_onepo_step
import Theorems.hex_87.hex_40.Thm_N4Code_universalBetter_trans


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (hnc1 : ¬ ClassI C) (h1pos : 0 < count C 1)
    (h : totalCounts C {1, 3, 5, 6} = n) :
    ∃ C' : Code n, (IsLinear C' ∨ ClassI C') ∧ UniversalBetter C' C ∧
      count C' 1 < count C 1 := by
  let P : ℕ → Prop := fun m => ∀ C₀ : Code n, totalCounts C₀ {1,3,5,6} = n →
      count C₀ 1 = m → 0 < m → ¬ ClassI C₀ →
      ∃ C' : Code n, (IsLinear C' ∨ ClassI C') ∧ UniversalBetter C' C₀ ∧ count C' 1 < count C₀ 1
  have hP : ∀ m : ℕ, P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro C₀ htot hmeas hpos hnc
      have hposC₀ : 0 < count C₀ 1 := by rw [hmeas]; exact hpos
      rcases onepo_step C₀ htot hnc hposC₀ with ⟨C₁, hb, ht₁, hm₁, hlin_of_one⟩
      by_cases hlin : IsLinear C₁
      · exact ⟨C₁, Or.inl hlin, hb, by omega⟩
      · by_cases hci : ClassI C₁
        · exact ⟨C₁, Or.inr hci, hb, by omega⟩
        · have hpos₁ : 0 < count C₁ 1 := by
            by_contra hnot
            have hzero : count C₁ 1 = 0 := by omega
            have hm1 : m = 1 := by omega
            have hc1 : count C₀ 1 = 1 := by rw [hmeas, hm1]
            exact hlin (hlin_of_one hc1)
          have hm₁lt : count C₁ 1 < m := by omega
          rcases ih (count C₁ 1) hm₁lt C₁ ht₁ rfl hpos₁ hci with ⟨C', hlc, hb', hlt⟩
          exact ⟨C', hlc, universalBetter_trans hb' hb, by omega⟩
  exact hP (count C 1) C h rfl h1pos hnc1
end N4Code
