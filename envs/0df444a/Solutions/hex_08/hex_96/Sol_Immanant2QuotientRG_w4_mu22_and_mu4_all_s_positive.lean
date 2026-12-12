-- Prove2me | solution 1 for Immanant2QuotientRG.w4_mu22_and_mu4_all_s_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:16:03.105554+00:00
-- url     : https://prove2.me/submissions/189ffe1e-94aa-4a29-9479-cd1022d02825

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (t : Nat) :
    let s : Int := (t : Int) + 3
    0 < (2 * s + 1) * (2 * s + 1) ∧
    0 < 2 * s - 5 ∧
    0 < s + 1 ∧ 0 < s + 2 ∧ 0 < s + 3 ∧ 0 < s + 4 ∧
    0 < s * s + s + 2 ∧ 0 < s * s + s + 4 ∧
    0 < s * s + s + 6 ∧ 0 < s * s + s + 8 ∧
    0 < s * s + s + 10 ∧ 0 < s * s + s + 12 := by
  dsimp only
  have hs0 : 0 ≤ (t : Int) + 3 := by omega
  have hsq : 0 ≤ ((t : Int) + 3) * ((t : Int) + 3) := Int.mul_nonneg hs0 hs0
  have h2s1 : 0 < (2 * ((t : Int) + 3) + 1) * (2 * ((t : Int) + 3) + 1) :=
    Int.mul_pos (by omega) (by omega)
  refine ⟨h2s1, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega⟩
