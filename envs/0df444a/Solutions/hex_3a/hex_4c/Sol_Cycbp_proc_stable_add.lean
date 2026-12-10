-- Prove2me | solution 1 for Cycbp.proc_stable_add
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:54:27.038963+00:00
-- url     : https://prove2.me/submissions/0a83f825-9801-46be-bcf2-048e253e958c

import Definitions.hex_d8.hex_9b.Def_Cycbp_Basic

open Cycbp SimpleGraph

theorem solution {V : Type*} {k : ℕ} {G : SimpleGraph V} {i : ℕ}
    (h : proc k G i = proc k G (i + 1)) (t : ℕ) : proc k G (i + t) = proc k G i := by
  induction t with
  | zero => rfl
  | succ n ih =>
    have e : proc k G (i + (n + 1)) = step k (proc k G (i + n)) := by simp only [proc, ← Nat.add_assoc, Function.iterate_succ_apply']
    rw [e, ih]
    simp only [proc] at h ⊢
    rw [Function.iterate_succ_apply'] at h
    exact h.symm
