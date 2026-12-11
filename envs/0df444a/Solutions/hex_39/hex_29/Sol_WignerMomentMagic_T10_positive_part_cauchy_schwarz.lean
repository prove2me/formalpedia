-- Prove2me | solution 1 for WignerMomentMagic.T10_positive_part_cauchy_schwarz
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:54:08.028615+00:00
-- url     : https://prove2.me/submissions/148534ef-1416-49db-bc8c-085be95c2a82

import Definitions.hex_88.hex_46.Def_WignerMomentMagicCert_8DTR6V
import Theorems.hex_3c.hex_05.Thm_WignerMomentMagic_T09_nonneg_dist_H1_psd
import Theorems.hex_18.hex_22.Thm_WignerMomentMagic_sumPow_clampPos

open WignerMomentMagic

theorem solution (xs : List Int) :
    sumPosPow 2 xs * sumPosPow 2 xs ≤ sumPosPow 1 xs * sumPosPow 3 xs := by
  have hnn : ∀ y ∈ xs.map clampPos, 0 ≤ y := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
    unfold clampPos
    cases Int.decLt x 0 with
    | isTrue hx => simp [hx]
    | isFalse hx => simp [hx]; omega
  have h9 := T09_nonneg_dist_H1_psd (xs.map clampPos) hnn
  rw [sumPow_clampPos 1 (by omega) xs, sumPow_clampPos 2 (by omega) xs, sumPow_clampPos 3 (by omega) xs] at h9
  exact h9
