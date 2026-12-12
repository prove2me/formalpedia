-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.sum1_congr
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:05:23.443537+00:00
-- url     : https://prove2.me/submissions/0fc60adb-fd65-4f2c-8022-5a4183eef887

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem solution {f g : Nat → Int} :
    ∀ n : Nat, (∀ k, 1 ≤ k → k ≤ n → f k = g k) → sum1 f n = sum1 g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [sum1, sum1, solution n (fun k hk1 hkn => h k hk1 (by omega)), h (n + 1) (by omega) (by omega)]
