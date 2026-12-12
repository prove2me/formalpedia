-- Prove2me | solution 2 for ShiftedSemigroupCore.pigeonhole_nat
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:01:18.379073+00:00
-- url     : https://prove2.me/submissions/fc860a00-c533-411d-8006-b53b4ac9b024

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2

open ShiftedSemigroupCore

theorem solution : ∀ (m : Nat) (f : Nat → Nat),
    (∀ i, i ≤ m → f i < m) → ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  intro m
  induction m with
  | zero =>
    intro f hf
    have h0 := hf 0 (Nat.le_refl 0)
    omega
  | succ m ih =>
    intro f hf
    let g : Nat → Nat := fun i => if f i = m then f (m + 1) else f i
    by_cases htop : ∃ i, i ≤ m ∧ f i = f (m + 1)
    · rcases htop with ⟨i, hi, heq⟩
      exact ⟨i, m + 1, by omega, Nat.le_refl _, heq⟩
    · by_cases hfm : f (m + 1) = m
      · have hg : ∀ i, i ≤ m → f i < m := by
          intro i hi
          have hlt := hf i (by omega)
          have hne : f i ≠ m := fun heq => htop ⟨i, hi, by omega⟩
          omega
        rcases ih f hg with ⟨i, j, hij, hjm, heq⟩
        exact ⟨i, j, hij, by omega, heq⟩
      · have hg : ∀ i, i ≤ m → g i < m := by
          intro i hi
          dsimp [g]
          split
          · have hlt := hf (m + 1) (Nat.le_refl _)
            omega
          · rename_i hne
            have hlt := hf i (by omega)
            omega
        rcases ih g hg with ⟨i, j, hij, hjm, heq⟩
        dsimp [g] at heq
        by_cases hfi : f i = m
        · by_cases hfj : f j = m
          · exact ⟨i, j, hij, by omega, by omega⟩
          · simp only [hfi, hfj, ite_true, ite_false] at heq
            exact False.elim (htop ⟨j, hjm, heq.symm⟩)
        · by_cases hfj : f j = m
          · simp only [hfi, hfj, ite_true, ite_false] at heq
            exact False.elim (htop ⟨i, by omega, heq⟩)
          · simp only [hfi, hfj, ite_false] at heq
            exact ⟨i, j, hij, by omega, heq⟩
