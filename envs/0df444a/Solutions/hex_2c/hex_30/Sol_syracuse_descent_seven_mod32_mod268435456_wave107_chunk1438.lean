-- Prove2me | solution 1 for syracuse_descent_seven_mod32_mod268435456_wave107_chunk1438
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-02T14:28:59.831165+00:00
-- url     : https://prove2.me/submissions/2c261cc7-d55e-44e2-a55d-45526227c417

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_47.hex_9a.Def_syracuseSevenMod32New32Step18Wave107Chunk1438Classes
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring
import Theorems.hex_25.hex_13.Thm_CollatzFrontier_syracuse_terminal_budget_of_descent

set_option maxRecDepth 200000
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace SyrDescSevenMod268435456ChunkWave107Chunk1438

def v2 : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f + 1, x => if x % 2 = 0 then v2 f (x / 2) + 1 else 0

def ev (x : ℕ) : ℕ := v2 32 (3 * x + 1)

def nxt (x : ℕ) : ℕ := (3 * x + 1) / 2 ^ ev x

def chk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, x, rem, r => decide ((3 * x + 1) / 2 ^ min (ev x) rem < r)
  | k + 1, x, rem, r =>
      decide (ev x ≤ rem) && (decide (nxt x % 2 = 1) && chk k (nxt x) (rem - ev x) r)

theorem two_pow_v2_dvd : ∀ (f x : ℕ), 2 ^ v2 f x ∣ x := by
  intro f
  induction f with
  | zero => intro x; simp [v2]
  | succ f ih =>
    intro x
    unfold v2
    split_ifs with hx
    · obtain ⟨c, hc⟩ := ih (x / 2)
      refine ⟨c, ?_⟩
      have h2 : x = 2 * (x / 2) := by omega
      calc x = 2 * (x / 2) := h2
        _ = 2 * (2 ^ v2 f (x / 2) * c) := by rw [← hc]
        _ = 2 ^ (v2 f (x / 2) + 1) * c := by ring
    · simp

theorem row_eq (x : ℕ) : 3 * x + 1 = 2 ^ ev x * nxt x :=
  (Nat.mul_div_cancel' (two_pow_v2_dvd 32 (3 * x + 1))).symm

theorem chk_sound : ∀ (k x rem r : ℕ), chk k x rem r = true →
    (∀ i < k, nxt^[i + 1] x % 2 = 1) ∧
    ∃ e B : ℕ, 3 * nxt^[k] x + 1 = 2 ^ e * B ∧
      (∑ i ∈ Finset.range k, ev (nxt^[i] x)) + e ≤ rem ∧ B < r := by
  intro k
  induction k with
  | zero =>
    intro x rem r h
    simp only [chk, decide_eq_true_eq] at h
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero i), min (ev x) rem,
      (3 * x + 1) / 2 ^ min (ev x) rem, ?_, ?_, h⟩
    · have hd : 2 ^ min (ev x) rem ∣ 3 * x + 1 :=
        Dvd.dvd.trans (pow_dvd_pow 2 (Nat.min_le_left _ _)) (two_pow_v2_dvd 32 (3 * x + 1))
      simpa using (Nat.mul_div_cancel' hd).symm
    · simp
  | succ k ih =>
    intro x rem r h
    simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hle, hodd, hrest⟩ := h
    obtain ⟨hodds, e, B, hfin, hbud, hdesc⟩ := ih (nxt x) (rem - ev x) r hrest
    refine ⟨?_, e, B, ?_, ?_, hdesc⟩
    · intro i hi
      cases i with
      | zero => simpa using hodd
      | succ i =>
        rw [Function.iterate_succ_apply]
        exact hodds i (by omega)
    · rw [Function.iterate_succ_apply]; exact hfin
    · rw [Finset.sum_range_succ']
      simp only [Function.iterate_succ_apply, Function.iterate_zero, id_eq]
      omega

theorem class_descent (r : ℕ) (hc : chk 18 r 32 r = true) (q : ℕ) :
    syracuseStep^[19] (r + 2 ^ 32 * q) < r + 2 ^ 32 * q := by
  obtain ⟨hodds, e, B, hfin, hbud, hdesc⟩ := chk_sound 18 r 32 r hc
  exact CollatzFrontier.syracuse_terminal_budget_of_descent
    (fun i => ev (nxt^[i] r)) (fun i => nxt^[i] r) r 32 18 e B rfl
    (fun i _ => by
      show 3 * nxt^[i] r + 1 = 2 ^ ev (nxt^[i] r) * nxt^[i + 1] r
      rw [Function.iterate_succ_apply']
      exact row_eq _)
    (fun i hi => Nat.odd_iff.mpr (hodds i hi)) hfin hbud hdesc q

theorem all_checked : ∀ r ∈ syracuseSevenMod32New32Step18Wave107Chunk1438Classes, chk 18 r 32 r = true := by
  decide +kernel

end SyrDescSevenMod268435456ChunkWave107Chunk1438

theorem solution (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave107Chunk1438Classes) :
    syracuseStep^[19] n < n := by
  have hc := SyrDescSevenMod268435456ChunkWave107Chunk1438.all_checked _ h
  have hn : n = n % 4294967296 + 2 ^ 32 * (n / 4294967296) := by
    have := Nat.mod_add_div n 4294967296
    omega
  rw [hn]
  exact SyrDescSevenMod268435456ChunkWave107Chunk1438.class_descent _ hc _
