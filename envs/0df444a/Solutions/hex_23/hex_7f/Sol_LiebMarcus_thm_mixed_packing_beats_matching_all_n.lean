-- Prove2me | solution 1 for LiebMarcus.thm_mixed_packing_beats_matching_all_n
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:40:15.350989+00:00
-- url     : https://prove2.me/submissions/54b588d8-28e0-4eb0-9477-e8b556741807

import Mathlib
import Definitions.hex_49.hex_20.Def_LiebMarcusStability_8MTBCX

open LiebMarcus LiebMarcus.GInt LiebMarcus.EInt LiebMarcus.S2Int

theorem solution (n : Nat) (hn : 5 ≤ n) :
    n * (n - 1) < 2 * ((2 * n) / 3) * (2 * ((n + 1) / 2) - 1) := by
  obtain ⟨k, hk⟩ : ∃ k, n = 6*k ∨ n = 6*k+1 ∨ n = 6*k+2 ∨ n = 6*k+3 ∨ n = 6*k+4 ∨ n = 6*k+5 := ⟨n/6, by omega⟩
  rcases hk with h|h|h|h|h|h <;> subst h
  · have e1 : (2*(6*k))/3 = 4*k := by omega
    have e2 : (6*k+1)/2 = 3*k := by omega
    rw [e1, e2]; have : 1 ≤ k := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
    have : 6*(m+1)-1 = 6*m+5 := by omega
    have h2 : 2*(3*(m+1))-1 = 6*m+5 := by omega
    rw [this, h2]; nlinarith
  · have e1 : (2*(6*k+1))/3 = 4*k := by omega
    have e2 : (6*k+1+1)/2 = 3*k+1 := by omega
    rw [e1, e2]; have : 1 ≤ k := by omega
    obtain ⟨m, rfl⟩ : ∃ m, k = m+1 := ⟨k-1, by omega⟩
    have h2 : 2*(3*(m+1)+1)-1 = 6*m+7 := by omega
    have h3 : 6*(m+1)+1-1 = 6*m+6 := by omega
    rw [h2, h3]; nlinarith
  · have e1 : (2*(6*k+2))/3 = 4*k+1 := by omega
    have e2 : (6*k+2+1)/2 = 3*k+1 := by omega
    rw [e1, e2]
    have h2 : 2*(3*k+1)-1 = 6*k+1 := by omega
    have h3 : 6*k+2-1 = 6*k+1 := by omega
    rw [h2, h3]; nlinarith
  · have e1 : (2*(6*k+3))/3 = 4*k+2 := by omega
    have e2 : (6*k+3+1)/2 = 3*k+2 := by omega
    rw [e1, e2]
    have h2 : 2*(3*k+2)-1 = 6*k+3 := by omega
    have h3 : 6*k+3-1 = 6*k+2 := by omega
    rw [h2, h3]; nlinarith
  · have e1 : (2*(6*k+4))/3 = 4*k+2 := by omega
    have e2 : (6*k+4+1)/2 = 3*k+2 := by omega
    rw [e1, e2]
    have h2 : 2*(3*k+2)-1 = 6*k+3 := by omega
    have h3 : 6*k+4-1 = 6*k+3 := by omega
    rw [h2, h3]; nlinarith
  · have e1 : (2*(6*k+5))/3 = 4*k+3 := by omega
    have e2 : (6*k+5+1)/2 = 3*k+3 := by omega
    rw [e1, e2]
    have h2 : 2*(3*k+3)-1 = 6*k+5 := by omega
    have h3 : 6*k+5-1 = 6*k+4 := by omega
    rw [h2, h3]; nlinarith
