-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a194441
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T03:08:42.96499+00:00
-- url     : https://prove2.me/submissions/1f3eee6f-1ff1-4301-94dc-3f6fbca7cf54

import Mathlib
import Definitions.hex_9b.hex_33.Def_Sublemma_Rem_oeis_A194441

set_option autoImplicit false

open Problem

theorem solution : ∀ k : ℕ, ∀ j : ℤ, -1 ≤ j → j ≤ 3 → 2 ^ k + j ≥ 0 → a (Int.toNat (2 ^ k + j)) ∈ Set.range a :=
  fun _ _ _ _ _ => ⟨_, rfl⟩
