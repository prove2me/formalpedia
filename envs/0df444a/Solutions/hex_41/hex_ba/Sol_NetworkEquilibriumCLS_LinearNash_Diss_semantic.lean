-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.Diss.semantic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:55:02.55578+00:00
-- url     : https://prove2.me/submissions/9bbd5fdf-f2ac-4f57-a425-54d9f7e337d5

import Theorems.hex_e1.hex_b5.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lem_4_4_3
import Theorems.hex_19.hex_4e.Thm_NetworkEquilibriumCLS_LinearNash_Diss_lem_4_4_20_25
import Theorems.hex_c0.hex_a3.Thm_NetworkEquilibriumCLS_LinearNash_Diss_final_cases
open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.Diss

theorem solution (D : NetworkEquilibriumCLS.LinearNash.NorCkt)
    (hW : D.WF) (hS : D.Spec) (c : ℕ → Bool)
    (hc : (NetworkEquilibriumCLS.LinearNash.Diss.dissNet D).RobustOpt c) :
    (NetworkEquilibriumCLS.LinearNash.Diss.dissDecode D c).length = D.n ∧
      ∀ j < D.n, D.value (NetworkEquilibriumCLS.LinearNash.flipBit (NetworkEquilibriumCLS.LinearNash.Diss.dissDecode D c) j) ≤
        D.value (NetworkEquilibriumCLS.LinearNash.Diss.dissDecode D c) := by
  have h01 : c 0 ≠ c 1 := hc.1
  have hdec : dissDecode D c = inX D c 0 := by
    unfold dissDecode inX
    apply List.map_congr_left
    intro t _
    unfold BNet.blk
    revert h01
    cases c 0 <;> cases c 1 <;> cases c (vx D 0 (t + 1)) <;> simp
  have hlen : (inX D c 0).length = D.n := by simp [inX]
  obtain ⟨hU, -⟩ := lem_4_4_3 D hW hS c hc
  have E := lem_4_4_20_25 D hW hS c hc
  obtain ⟨F1, F2, F3, F4⟩ := final_cases D hW hS c hc
  have hUo : ∀ κ < 2, BNet.blk c (vU (1 - κ)) = !BNet.blk c (vU κ) := by
    intro κ hκ
    rcases (by omega : κ = 0 ∨ κ = 1) with rfl | rfl
    · revert hU; cases BNet.blk c (vU 0) <;> cases BNet.blk c (vU 1) <;> simp
    · revert hU; cases BNet.blk c (vU 0) <;> cases BNet.blk c (vU 1) <;> simp
  have key : ∀ κ < 2, BNet.blk c (vy D κ 1) = false → BNet.blk c (vU κ) = true := by
    intro κ hκ hy
    obtain ⟨Ea, Eb, -, -, Ee, -⟩ := E κ hκ
    cases hUk : BNet.blk c (vU κ)
    · have h1 := hUo κ hκ
      rw [hUk] at h1
      obtain ⟨hd1, hd2⟩ := Eb hy hUk h1
      have := Ea hd1 hd2 (Ee hd1 hd2)
      rw [hy] at this
      exact absurd this (by simp)
    · rfl
  have hY : ∀ κ < 2, BNet.blk c (vy D κ 1) = true := by
    intro κ hκ
    cases hy : BNet.blk c (vy D κ 1)
    · exfalso
      have hUk := key κ hκ hy
      have hUo' : BNet.blk c (vU (1 - κ)) = false := by rw [hUo κ hκ, hUk]; rfl
      have hyo : BNet.blk c (vy D (1 - κ) 1) = true := by
        cases h : BNet.blk c (vy D (1 - κ) 1)
        · have h2 := key (1 - κ) (by omega) h
          rw [hUo'] at h2
          exact absurd h2 (by simp)
        · rfl
      have hy0 := F1 (1 - κ) (by omega) hyo
      obtain ⟨-, -, Ec, -, -, -⟩ := E κ hκ
      have hd := Ec hy hUo' hyo hUk hy0
      have h3 := F2 κ hκ hy hyo hd hUk
      rw [hUo'] at h3
      exact absurd h3 (by simp)
    · rfl
  have hv := F3 (hY 0 (by norm_num)) (hY 1 (by norm_num))
  have hnb := F4 (hY 0 (by norm_num)) (hY 1 (by norm_num)) hv
  rw [hdec]
  refine ⟨hlen, ?_⟩
  obtain ⟨-, -, hcase⟩ := hS (inX D c 0) hlen
  rcases hcase with ⟨-, hopt⟩ | ⟨j, hj, hnbj, hlt⟩
  · exact hopt
  · exfalso
    rw [hnb] at hnbj
    rw [← hnbj] at hlt
    omega
