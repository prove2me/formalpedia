-- Prove2me | solution 1 for FrontierF134.diam2_offdiag_complement
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:24:35.496374+00:00
-- url     : https://prove2.me/submissions/be805f6b-f640-4d28-a370-7176bfd3298c

theorem solution (a : Int) (ha : a = 0 ∨ a = 1) :
    (a = 0 → 2 - a = 2) ∧ (a = 1 → 2 - a = 1) := by
  constructor <;> intro h <;> subst h <;> omega
