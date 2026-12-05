-- Prove2me | solution 1 for GlobalTheory.DefU.InfDecomp.list_prod_map_mulSingle
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:09:09.095055+00:00
-- url     : https://prove2.me/submissions/ceaff1d7-71f7-4176-a438-22bfa2eee65e

import Mathlib

theorem solution {ι M : Type} [DecidableEq ι] [Monoid M] (w : ι) (a : M) :
    ∀ l : List ι, l.Nodup → (l.map (Pi.mulSingle w a : ι → M)).prod = if w ∈ l then a else 1 := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro h
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.prod_cons, ih h.2]
    by_cases hi : i = w
    · subst hi
      simp [h.1]
    · simp [Pi.mulSingle_apply, hi, Ne.symm hi]
