-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:04:36.692928+00:00
-- url     : https://prove2.me/submissions/193f1db6-e999-44e3-9eae-e67f41e3e6a4

import Mathlib
import Theorems.hex_cf.hex_42.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_cell
import Theorems.hex_1f.hex_2b.Thm_NetworkEquilibriumCLS_LinearNash_FGHS22_lemma_4_3_cells

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem cellIdx_bounds (N : ℕ) (hN : 1 ≤ N) (x : ℝ) (hx0 : 0 ≤ x) (hxN : x ≤ N) :
    0 ≤ cellIdx N x ∧ cellIdx N x + 1 ≤ (N : ℤ) ∧ ((cellIdx N x : ℤ) : ℝ) ≤ x ∧
      x ≤ ((cellIdx N x : ℤ) : ℝ) + 1 := by
  unfold cellIdx
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  have h3 : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx0
  rcases le_or_gt ⌊x⌋ ((N : ℤ) - 1) with h | h
  · rw [min_eq_right h, max_eq_right h3]
    exact ⟨h3, by omega, h1, h2.le⟩
  · rw [min_eq_left h.le, max_eq_right (by omega)]
    have : (N : ℝ) ≤ x := by
      have : ((N : ℤ) : ℝ) ≤ (⌊x⌋ : ℝ) := by exact_mod_cast (show (N : ℤ) ≤ ⌊x⌋ by omega)
      push_cast at this; linarith
    refine ⟨by omega, by omega, ?_, ?_⟩ <;> push_cast <;> linarith

theorem solution (I : AbsInst) (hI : I.Valid) (x y : ℝ)
    (hx0 : 0 ≤ x) (hxN : x ≤ I.N) (hy0 : 0 ≤ y) (hyN : y ≤ I.N)
    (hx1 : 0 < x → gridFx I.gridD I.N x y ≤ 1 / 100)
    (hx2 : x < I.N → -(1 / 100) ≤ gridFx I.gridD I.N x y)
    (hy1 : 0 < y → gridFy I.gridD I.N x y ≤ 1 / 100)
    (hy2 : y < I.N → -(1 / 100) ≤ gridFy I.gridD I.N x y) :
    I.CellInRegion (cellIdx I.N x) (cellIdx I.N y) := by
  have hN : 1 ≤ I.N := by
    unfold AbsInst.N AbsInst.V AbsInst.K AbsInst.U
    have := Nat.one_le_two_pow (n := I.n); have := Nat.one_le_two_pow (n := I.m)
    nlinarith
  obtain ⟨hX0, hXN, hXx, hxX⟩ := cellIdx_bounds I.N hN x hx0 hxN
  obtain ⟨hY0, hYN, hYy, hyY⟩ := cellIdx_bounds I.N hN y hy0 hyN
  by_contra hR
  have hc := lemma_4_3_cells I hI _ _ hX0 hXN hY0 hYN hR
  have hk := lemma_4_3_cell (I.N : ℤ) _ _ _ _ _ _ hX0 hXN hY0 hYN hc
  apply hk (x - cellIdx I.N x) (y - cellIdx I.N y) (by linarith) (by linarith) (by linarith)
    (by linarith)
  have hNR : (((I.N : ℤ)) : ℝ) = (I.N : ℝ) := by push_cast; rfl
  simp only [add_sub_cancel, hNR]
  exact ⟨hx1, hx2, hy1, hy2⟩
