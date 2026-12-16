-- Prove2me | solution 1 for Sublemma.NumberTheory.representative
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T16:07:02.789202+00:00
-- url     : https://prove2.me/submissions/539bb02e-606e-46f8-96ce-4ec6ccc946d0

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Fin.Basic

theorem solution {M : ℕ} (hM : 0 < M) (z : ℤ) :
    ∃ x : Fin M, (M : ℤ) ∣ z - (x.val : ℤ) := by
  have hpos : (0 : ℤ) < M := by exact_mod_cast hM
  have hnonneg := Int.emod_nonneg z hpos.ne'
  refine ⟨⟨(z % M).toNat, (Int.toNat_lt hnonneg).mpr (Int.emod_lt_of_pos z hpos)⟩, ?_⟩
  simpa only [Int.toNat_of_nonneg hnonneg] using
    (Int.dvd_self_sub_emod (x := z) (m := (M : ℤ)))
