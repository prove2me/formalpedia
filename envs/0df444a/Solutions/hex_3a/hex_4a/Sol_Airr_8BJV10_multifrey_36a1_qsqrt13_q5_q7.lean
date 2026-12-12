-- Prove2me | solution 1 for Airr_8BJV10.multifrey_36a1_qsqrt13_q5_q7
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T06:35:52.259922+00:00
-- url     : https://prove2.me/submissions/2fb9ee9c-6680-4254-8a85-c70af6c4a91a

import Definitions.hex_98.hex_10.Def_BealCycle8_8BJV10

open Airr_8BJV10

theorem solution :
    (∀ x y : Fin 5, (x.val ^ 3 + y.val ^ 6) % 5 ≠ 0 →
      let B := (y.val * y.val) % 5
      let A := (y.val ^ 3) % 5
      let t1m := ellTrace 5 ((3 * x.val * B) % 5) ((5 + x.val ^ 3 % 5 - B ^ 3 % 5) % 5)
      let t2p1 := ellTrace 5 ((3 * x.val) % 5) ((2 * A) % 5)
      let t1p := ellTrace 5 ((3 * x.val * B) % 5) ((5 + B ^ 3 % 5 - x.val ^ 3 % 5) % 5)
      let t2p2 := ellTrace 5 ((2 * x.val) % 5) ((A) % 5)
      is2313Smooth (Nat.gcd t1m.natAbs (t2p1 ^ 2 - 13).natAbs) = true ∧
      is2313Smooth (Nat.gcd t1p.natAbs (t2p2 ^ 2 - 13).natAbs) = true) ∧
    (∀ x y : Fin 7, (x.val ^ 3 + y.val ^ 6) % 7 ≠ 0 →
      let B := (y.val * y.val) % 7
      let A := (y.val ^ 3) % 7
      let t1m := ellTrace 7 ((3 * x.val * B) % 7) ((7 + x.val ^ 3 % 7 - B ^ 3 % 7) % 7)
      let t2p1 := ellTrace 7 ((3 * x.val) % 7) ((2 * A) % 7)
      let t1p := ellTrace 7 ((3 * x.val * B) % 7) ((7 + B ^ 3 % 7 - x.val ^ 3 % 7) % 7)
      let t2p2 := ellTrace 7 ((5 * x.val) % 7) ((2 * A) % 7)
      is2313Smooth (Nat.gcd (t1m - (-4)).natAbs (t2p1 ^ 2 - 13).natAbs) = true ∧
      is2313Smooth (Nat.gcd (t1p - (-4)).natAbs (t2p2 ^ 2 - 13).natAbs) = true) := by
  decide
