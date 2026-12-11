-- Prove2me | solution 2 for Airr_9CEV3D.binom_self
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T12:53:38.538073+00:00
-- url     : https://prove2.me/submissions/e5ceba62-7530-4d09-84b2-1ac35a79d542

import Definitions.hex_44.hex_c2.Def_SchemeDistanceSNFCore_9CEV3D

open Airr_9CEV3D

theorem binom_self_aux (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => simp [binom]
  | succ n ih =>
    have : binom n (n+1) = 0 := by
      have : ∀ m k, m < k → binom m k = 0 := by
        intro m; induction m with
        | zero => intro k h; cases k <;> simp_all [binom]
        | succ m ih2 => intro k h; cases k with
          | zero => omega
          | succ k => simp only [binom]; rw [ih2 k (by omega), ih2 (k+1) (by omega)]
      exact this n (n+1) (by omega)
    simp only [binom]; rw [ih, this]

theorem solution (n : Nat) : binom n n = 1 := binom_self_aux n
