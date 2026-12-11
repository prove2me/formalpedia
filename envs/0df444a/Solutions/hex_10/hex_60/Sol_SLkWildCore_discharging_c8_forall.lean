-- Prove2me | solution 1 for SLkWildCore.discharging_c8_forall
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T21:20:34.676919+00:00
-- url     : https://prove2.me/submissions/fb499149-9402-4a10-a0e6-cf3d6e41c52f

import Definitions.hex_3f.hex_40.Def_SLkWildCore_869AMT

open SLkWildCore SLkWildCore.C8Config
theorem solution :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 : Bool,
      let c : C8Config := ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
      c.orthIndep = true → c.maxIncomingCharge ≤ 8 := by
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
