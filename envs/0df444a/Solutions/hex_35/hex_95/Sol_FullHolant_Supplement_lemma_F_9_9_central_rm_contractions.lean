-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_9_central_rm_contractions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:46:03.913443+00:00
-- url     : https://prove2.me/submissions/8d622afd-c2c0-42e7-b94b-936748f66a1f

import Mathlib.Data.Nat.Bitwise

theorem solution :
    ∀ q < 8, ∀ p < q, ∀ y < 256,
      ((List.range 16).filter (fun au =>
          decide (au / 2 ≠ 0) &&
          ((au % 2 == 1) ^^ ((au / 2).testBit 0 && p.testBit 0) ^^ ((au / 2).testBit 1 && p.testBit 1) ^^
              ((au / 2).testBit 2 && p.testBit 2)) !=
            ((au % 2 == 1) ^^ ((au / 2).testBit 0 && q.testBit 0) ^^ ((au / 2).testBit 1 && q.testBit 1) ^^
              ((au / 2).testBit 2 && q.testBit 2)) &&
          (List.range 8).all (fun t => t == p || t == q ||
            (((au % 2 == 1) ^^ ((au / 2).testBit 0 && t.testBit 0) ^^ ((au / 2).testBit 1 && t.testBit 1) ^^
              ((au / 2).testBit 2 && t.testBit 2)) == y.testBit t)))).length =
        if (List.range 8).all (fun t => t == p || t == q || y.testBit t != y.testBit (t ^^^ (p ^^^ q)))
        then 1 else 0 := by
  decide +kernel
