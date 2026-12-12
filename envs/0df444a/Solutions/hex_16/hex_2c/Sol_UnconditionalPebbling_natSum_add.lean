-- Prove2me | solution 1 for UnconditionalPebbling.natSum_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:57:39.669358+00:00
-- url     : https://prove2.me/submissions/cb0fced0-5187-4053-9d61-296fb5c05752

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem solution (n : Nat) (f g : Nat → Nat) :
    natSum n (fun i => f i + g i) = natSum n f + natSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [natSum, ih]; omega
