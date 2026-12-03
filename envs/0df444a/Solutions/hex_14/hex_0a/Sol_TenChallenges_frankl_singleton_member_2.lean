-- Prove2me | solution 2 for TenChallenges.frankl_singleton_member
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-02T23:09:34.915524+00:00
-- url     : https://prove2.me/submissions/6d0d7c31-b25d-4b48-9e69-a53cd93e3c9d

import Definitions.hex_dd.hex_7d.Def_TenChallenges_UnionClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem solution {U : Type*} [DecidableEq U] (F : Finset (Finset U))
    (huc : IsUnionClosed F) {x : U} (hx : ({x} : Finset U) ∈ F) :
    density F x ≥ 1 / 2 := by
  classical
  have hinj : (F.filter fun A => x ∉ A).card ≤ (F.filter fun A => x ∈ A).card := by
    apply Finset.card_le_card_of_injOn (fun A => insert x A)
    · intro A hA
      have hm := (Finset.mem_filter.mp hA).1
      exact Finset.mem_filter.mpr ⟨by simpa using huc hx hm, Finset.mem_insert_self _ _⟩
    · intro A ha B hb he
      have hA := (Finset.mem_filter.mp ha).2
      have hB := (Finset.mem_filter.mp hb).2
      simpa [Finset.erase_insert hA, Finset.erase_insert hB] using
        congrArg (fun S : Finset U => S.erase x) he
  have part := Finset.card_filter_add_card_filter_not (s := F) (fun A => x ∈ A)
  have hp := Finset.card_pos.mpr (show F.Nonempty from ⟨_, hx⟩)
  have hcount : F.card ≤ 2 * (F.filter fun A => x ∈ A).card := by omega
  unfold density occurrences
  rw [max_eq_right hp]
  apply (div_le_div_iff₀ (by norm_num) (by exact_mod_cast hp)).mpr
  push_cast
  linarith [show (F.card : ℚ) ≤ 2 * ((F.filter fun A => x ∈ A).card : ℚ) by exact_mod_cast hcount]
