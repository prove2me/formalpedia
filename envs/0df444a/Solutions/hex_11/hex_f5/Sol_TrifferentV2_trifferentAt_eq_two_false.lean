-- Prove2me | solution 1 for TrifferentV2.trifferentAt_eq_two_false
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:32:37.99499+00:00
-- url     : https://prove2.me/submissions/5f6bf88e-2d92-494d-8ffe-ae39d6ebee07

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution :
    ∀ (xs zs : Word), trifferentAt xs xs zs = false
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: xs, c :: zs => by
    have hhead : isRainbowTriple a a c = false := by simp [isRainbowTriple]
    simp [trifferentAt, hhead, solution xs zs]
