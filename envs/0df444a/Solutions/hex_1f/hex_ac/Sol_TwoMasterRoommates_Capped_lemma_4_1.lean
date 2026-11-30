-- Prove2me | solution 1 for TwoMasterRoommates.Capped.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:13:32.262058+00:00
-- url     : https://prove2.me/submissions/1a168121-8f55-44a7-ae9a-125fc680cf32

import Mathlib
import Definitions.hex_d3.hex_ed.Def_TwoMasterRoommates_Capped_NormalForm

set_option autoImplicit false
set_option relaxedAutoImplicit false

open TwoMasterRoommates.Capped

theorem solution {R : Type} [LinearOrder R] {n : ℕ} (I : Instance R n)
    (M : Fin n → Fin n) (h : ∀ u v, ¬ Blocks I M u v) (i j : R) :
    (¬ ∃ u v, I.isA u = true ∧ WrongActive I M i j u ∧
      I.isA v = false ∧ WrongActive I M i j v) ∧
    (∀ u v, I.isA u = true → I.isA v = true → OwnActive I M i j u →
      OwnActive I M i j v → u = v) ∧
    (∀ u v, I.isA u = false → I.isA v = false → OwnActive I M i j u →
      OwnActive I M i j v → u = v) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨u, v, hu, hwu, hv, hwv⟩
    unfold WrongActive at hwu hwv
    rw [if_pos hu] at hwu
    rw [if_neg (by simp [hv])] at hwv
    apply h u v
    refine ⟨fun huv => by rw [huv, hv] at hu; exact absurd hu (by simp), ?_, ?_⟩
    · unfold Instance.r; rw [if_pos hu]; exact lt_of_le_of_lt hwv.2.1 hwu.2.2
    · unfold Instance.r; rw [if_neg (by simp [hv])]; exact lt_of_le_of_lt hwu.2.1 hwv.2.2
  · intro u v hu hv hou hov
    unfold OwnActive at hou hov
    rw [if_pos hu] at hou
    rw [if_pos hv] at hov
    by_contra huv
    apply h u v
    refine ⟨huv, ?_, ?_⟩
    · unfold Instance.r; rw [if_pos hu]; exact lt_of_le_of_lt hov.1 hou.2
    · unfold Instance.r; rw [if_pos hv]; exact lt_of_le_of_lt hou.1 hov.2
  · intro u v hu hv hou hov
    unfold OwnActive at hou hov
    rw [if_neg (by simp [hu])] at hou
    rw [if_neg (by simp [hv])] at hov
    by_contra huv
    apply h u v
    refine ⟨huv, ?_, ?_⟩
    · unfold Instance.r; rw [if_neg (by simp [hu])]; exact lt_of_le_of_lt hov.1 hou.2
    · unfold Instance.r; rw [if_neg (by simp [hv])]; exact lt_of_le_of_lt hou.1 hov.2
