-- Prove2me | solution 1 for MindUpload.OneLostAudit.exists_admissible_at_capacity
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-10T07:38:20.178792+00:00
-- url     : https://prove2.me/submissions/faac8319-4f49-4f93-b560-df887c67ce61

import Definitions.hex_f5.hex_73.Def_MindUpload_OneLostAudit_admissible
import Mathlib.Data.Nat.Init
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List.Defs

open MindUpload.OneLostAudit

lemma admissible_head_ec {cap a : ℕ} {gs : List ℕ} (h : admissible cap (a :: gs)) :
    1 ≤ a ∧ a < cap := by
  cases gs with
  | nil => exact h
  | cons b tl => exact ⟨h.1, h.2.1⟩

lemma exists_admissible_at_capacity_aux_ec {cap : ℕ} (hc : 2 ≤ cap) : ∀ (n : ℕ),
    ∃ gs : List ℕ, gs.length = n ∧
      gs.sum = (n / 2) * cap + (n % 2) * (cap - 1) ∧ admissible cap gs := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      rcases (by omega : n = 0 ∨ n = 1 ∨ 2 ≤ n) with rfl | rfl | hn
      · refine ⟨[], rfl, by simp, ?_⟩
        trivial
      · refine ⟨[cap - 1], rfl, by simp, ?_⟩
        exact ⟨by omega, by omega⟩
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
        obtain ⟨gs, hlen, hsum, hadm⟩ := ih m (by omega)
        have hd : (m + 2) / 2 = m / 2 + 1 := by omega
        have hmd : (m + 2) % 2 = m % 2 := by omega
        refine ⟨(cap - 1) :: 1 :: gs, ?_, ?_, ?_⟩
        · simp [hlen]
        · simp only [List.sum_cons, hsum, hd, hmd, Nat.add_mul, Nat.one_mul]
          omega
        · refine ⟨by omega, by omega, by omega, ?_⟩
          cases gs with
          | nil => exact ⟨Nat.le_refl 1, by omega⟩
          | cons b tl =>
              have hb := (admissible_head_ec hadm).2
              exact ⟨Nat.le_refl 1, by omega, by omega, hadm⟩

theorem solution (cap n : ℕ) (hc : 2 ≤ cap) :
    ∃ gs : List ℕ, gs.length = n ∧
      gs.sum = (n / 2) * cap + (n % 2) * (cap - 1) ∧ admissible cap gs :=
  exists_admissible_at_capacity_aux_ec hc n
