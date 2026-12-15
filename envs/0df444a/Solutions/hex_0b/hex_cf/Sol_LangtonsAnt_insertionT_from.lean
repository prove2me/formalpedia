-- Prove2me | solution 1 for LangtonsAnt.insertionT_from
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:35:52.513823+00:00
-- url     : https://prove2.me/submissions/14cc45bb-009f-4e5e-8cbc-cc41763d4dc5

import Definitions.hex_dd.hex_db.Def_LangtonsAnt_Timed
import Theorems.hex_21.hex_5c.Thm_LangtonsAnt_insertionT
import Theorems.hex_6b.hex_44.Thm_LangtonsAnt_run_add

open LangtonsAnt in
theorem solution {L : Leveling} {P : Nat} (hP : 0 < P) {n : Nat} {σ : State} {s : Int}
    {k₀ : Nat} {τ₀ : State} {s₀ : Int} {m₀ : Nat} {V₀ : Cell → Prop}
    {k : Nat} {τ : State} {s' : Int} {m : Nat} {V : Cell → Prop}
    (h₀ : GuardedT L P n σ s k₀ τ₀ s₀ m₀ V₀) (h : GuardedT L P n τ₀ s₀ k τ s' m V) :
    run (k₀ + P * n * m₀ + (k + P * n * m)) (stretchN L s n σ) = stretchN L s' n τ ∧
      ∀ t, t < k + P * n * m → V (run (k₀ + P * n * m₀ + t) (stretchN L s n σ)).pos := by
  obtain ⟨_, e₀, _⟩ := insertionT hP h₀
  obtain ⟨_, e2, hv⟩ := insertionT hP h
  refine ⟨?_, fun t ht => ?_⟩
  · rw [run_add, e₀, e2]
  · rw [run_add, e₀]
    exact hv t ht
