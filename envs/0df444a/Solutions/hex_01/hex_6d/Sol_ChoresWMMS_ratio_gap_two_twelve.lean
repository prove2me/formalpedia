-- Prove2me | solution 1 for ChoresWMMS.ratio_gap_two_twelve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:21:13.865775+00:00
-- url     : https://prove2.me/submissions/a9ff39ee-7a16-4529-be27-e13aad406731

import Theorems.hex_4c.hex_92.Thm_ChoresWMMS_exists_twelve_wmms
import Theorems.hex_22.hex_ed.Thm_ChoresWMMS_theorem_4

open ChoresWMMS Finset

theorem solution :
    (∀ (N M : Type) [Fintype N] [DecidableEq N] [Nonempty N] [Fintype M] [DecidableEq M]
        (I : ChoresWMMS.Instance N M), I.Valid → ∃ A : M → N, IsApproxWMMS I 12 A) ∧
    (∀ β : ℝ, β < 2 → ∃ (n m : ℕ) (_ : NeZero n) (I : ChoresWMMS.Instance (Fin n) (Fin m)),
        I.Valid ∧ I.Normalized ∧ ∀ A : Fin m → Fin n, ¬ IsApproxWMMS I β A) := by
  refine ⟨fun N M _ _ _ _ _ I hI => exists_twelve_wmms N M I hI, fun β hβ => ?_⟩
  set ε := min ((2 - β) / 2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hβε : β < 2 - ε := by
    have : ε ≤ (2 - β) / 2 := min_le_left _ _
    linarith
  obtain ⟨n, m, hn, I, hV, hN, -, hNo⟩ := theorem_4 ε hε0 hε1
  exact ⟨n, m, hn, I, hV, hN, fun A => hNo A β hβε⟩
