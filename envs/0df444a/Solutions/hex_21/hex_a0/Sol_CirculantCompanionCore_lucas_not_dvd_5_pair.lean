-- Prove2me | solution 1 for CirculantCompanionCore.lucas_not_dvd_5_pair
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:39:53.265485+00:00
-- url     : https://prove2.me/submissions/d73b3377-17a5-4dd4-9e84-e659b6d78c47

import Definitions.hex_15.hex_ef.Def_CirculantCompanionSNFCore_8K59M6

open CirculantCompanionCore

theorem solution (n : Nat) :
    lucas n % 5 ≠ 0 ∧ lucas (n + 1) % 5 ≠ 0 ∧
    ((lucas n % 5 = 2 ∧ lucas (n + 1) % 5 = 1) ∨
     (lucas n % 5 = 1 ∧ lucas (n + 1) % 5 = 3) ∨
     (lucas n % 5 = 3 ∧ lucas (n + 1) % 5 = 4) ∨
     (lucas n % 5 = 4 ∧ lucas (n + 1) % 5 = 2)) := by
  induction n with
  | zero =>
    refine ⟨by decide, by decide, Or.inl ⟨by decide, by decide⟩⟩
  | succ k ih =>
    rcases ih with ⟨_, _, hcase⟩
    have hstep : lucas (k + 1 + 1) = lucas (k + 1) + lucas k := rfl
    rcases hcase with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨by omega, by omega, Or.inr (Or.inl ⟨h1, by omega⟩)⟩
    · refine ⟨by omega, by omega, Or.inr (Or.inr (Or.inl ⟨h1, by omega⟩))⟩
    · refine ⟨by omega, by omega, Or.inr (Or.inr (Or.inr ⟨h1, by omega⟩))⟩
    · refine ⟨by omega, by omega, Or.inl ⟨h1, by omega⟩⟩
