-- Prove2me | solution 1 for SignedBrouwerCore.layer_cake_chebyshev_product
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T04:38:03.24491+00:00
-- url     : https://prove2.me/submissions/d954c41e-b5cf-4900-b966-eccae8b93fa1

import Definitions.hex_c2.hex_ce.Def_SignedBrouwerExactExponentCore_95ABR7

open SignedBrouwerCore

theorem solution (k R : Nat) (h : R ≤ k) :
    (k + R) * (k - R) + R * R = k * k := by
  have h1 : (k + R) * (k - R) + (k + R) * R = (k + R) * k := by
    rw [← Nat.mul_add, Nat.sub_add_cancel h]
  have h2 : (k + R) * R = k * R + R * R := Nat.add_mul k R R
  have h3 : (k + R) * k = k * k + R * k := Nat.add_mul k R k
  have h4 : k * R = R * k := Nat.mul_comm k R
  omega
