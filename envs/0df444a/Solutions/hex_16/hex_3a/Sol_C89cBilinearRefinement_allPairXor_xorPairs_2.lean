-- Prove2me | solution 2 for C89cBilinearRefinement.allPairXor_xorPairs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T05:27:56.462522+00:00
-- url     : https://prove2.me/submissions/47f11360-6c01-4e85-8393-ec26385084dc

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem solution :
    ∀ (ps1 ps2 : List (Bool × Bool)) (c1 c2 : Bool),
      ps1.length = ps2.length →
      allPairXor c1 ps1 = true →
      allPairXor c2 ps2 = true →
      allPairXor (xor c1 c2) (xorPairs ps1 ps2) = true
  | [], [], _, _, _, _, _ => rfl
  | (a1, b1) :: r1, (a2, b2) :: r2, c1, c2, hlen, h1, h2 => by
    simp only [allPairXor, Bool.and_eq_true, beq_iff_eq] at h1 h2
    simp only [xorPairs, allPairXor, Bool.and_eq_true, beq_iff_eq]
    constructor
    · rw [← h1.1, ← h2.1]
      cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> rfl
    · exact solution r1 r2 c1 c2 (Nat.succ.inj hlen) h1.2 h2.2
