-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.sum1_pred
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:25:32.765195+00:00
-- url     : https://prove2.me/submissions/7efbda97-6b3c-44ef-8f0f-ee36c8f65bf0

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution (g : Nat → Int) : ∀ n : Nat, 1 ≤ n → sum1 g n = sum1 g (n - 1) + g n
  | 0, hn => by omega
  | m + 1, _ => rfl
