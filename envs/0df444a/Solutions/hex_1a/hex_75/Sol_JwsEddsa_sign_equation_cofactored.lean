-- Prove2me | solution 1 for JwsEddsa.sign_equation_cofactored
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-17T20:44:56.662584+00:00
-- url     : https://prove2.me/submissions/b688e478-04bb-4e44-addd-52aec5314e49

import Mathlib
import Definitions.hex_a6.hex_d8.Def_JwsEddsa

open JwsEddsa

theorem solution {G : Type} [AddCommGroup G] (B : G) (L r k s : ℕ)
    (hLB : L • B = 0) (c : ℕ) :
    c • (scalarS L r k s • B) = c • (r • B) + c • (k • (s • B)) := by
  have h1 : (r + k * s) • B = scalarS L r k s • B := by
    have hdm : L * ((r + k * s) / L) + (r + k * s) % L = r + k * s := Nat.div_add_mod _ _
    calc (r + k * s) • B
        = (L * ((r + k * s) / L) + (r + k * s) % L) • B := by rw [hdm]
      _ = ((r + k * s) / L) • (L • B) + scalarS L r k s • B := by
          rw [add_nsmul, mul_nsmul]; rfl
      _ = scalarS L r k s • B := by rw [hLB, smul_zero, zero_add]
  rw [← h1, add_nsmul, mul_comm k s, mul_nsmul, smul_add]
