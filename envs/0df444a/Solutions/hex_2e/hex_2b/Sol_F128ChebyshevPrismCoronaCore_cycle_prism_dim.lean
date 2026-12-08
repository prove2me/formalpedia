-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.cycle_prism_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:21:20.900371+00:00
-- url     : https://prove2.me/submissions/197d3096-25fd-4436-94cb-61b1aa04c698

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (n r : Nat) (hr : 2 <= r) :
    n * (r - 2) + 2 * n = n * r := by
  have h1 : r - 2 + 2 = r := Nat.sub_add_cancel hr
  calc
    n * (r - 2) + 2 * n = n * (r - 2) + n * 2 := by rw [Nat.mul_comm 2 n]
    _ = n * (r - 2 + 2) := (Nat.mul_add n (r - 2) 2).symm
    _ = n * r := by rw [h1]
