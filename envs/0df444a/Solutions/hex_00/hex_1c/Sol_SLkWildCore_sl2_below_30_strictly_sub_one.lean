-- Prove2me | solution 1 for SLkWildCore.sl2_below_30_strictly_sub_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:19:56.310543+00:00
-- url     : https://prove2.me/submissions/0ab99966-353a-4605-bc2c-aaae96e928b8

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution : checkAllNBelow30 = true := by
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
