-- Prove2me | solution 1 for SLkWildCore.v5_three_shifts_cover_Z5
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:20:42.232086+00:00
-- url     : https://prove2.me/submissions/5f0ebaf2-49f7-4188-9c17-7b918cbce3cd

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution (r : Nat) :
    let d := r % 5
    (d = 0 ∨ d = 2) ∨ ((d + 4) % 5 = 0 ∨ (d + 4) % 5 = 2) ∨ ((d + 3) % 5 = 0 ∨ (d + 3) % 5 = 2) := by
  first
    | decide
    | rfl
    | (intros; omega)
    | (simp only []; omega)
    | (refine ⟨?_, ?_⟩ <;> omega)
    | (intro r; simp only []; omega)
    | decide +kernel
    | (unfold det2 det3; grind)
    | (unfold det2; grind)
    | (unfold det3 det2; grind)
    | (intros; unfold det2 at *; grind)
    | (rcases hs with rfl | rfl <;> unfold det2 <;> (rw [Int.emod_emod_of_dvd] <;> grind))
    | grind
    | (intros; grind)
