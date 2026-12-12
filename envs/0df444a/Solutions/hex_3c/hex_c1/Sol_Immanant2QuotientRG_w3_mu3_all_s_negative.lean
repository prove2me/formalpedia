-- Prove2me | solution 1 for Immanant2QuotientRG.w3_mu3_all_s_negative
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:15:45.763668+00:00
-- url     : https://prove2.me/submissions/3fbcf26a-85bb-4562-a417-85410437f38a

import Definitions.hex_b4.hex_59.Def_Immanant2QuotientRG_92ZVHX

open Immanant2QuotientRG

theorem solution (t : Nat) :
    let s : Int := (t : Int) + 1
    0 < s ∧ 0 < s + 5 ∧ 0 < 2 * s - 1 ∧
    0 < (2 * s - 3) * (2 * s - 3) ∧
    0 < s * s + 5 * s + 2 ∧
    0 < s * s + s + 6 ∧ 0 < s * s + s + 8 := by
  dsimp only
  have hs0 : 0 ≤ (t : Int) + 1 := by omega
  have hsq : 0 ≤ ((t : Int) + 1) * ((t : Int) + 1) := Int.mul_nonneg hs0 hs0
  have h2s3_pos : 0 < (2 * ((t : Int) + 1) - 3) * (2 * ((t : Int) + 1) - 3) := by
    cases t with
    | zero => decide
    | succ k =>
      have hpos : 0 < 2 * ((k + 1 : Nat) : Int) + 2 - 3 := by omega
      have hval : 2 * (((k + 1 : Nat) : Int) + 1) - 3 = 2 * ((k + 1 : Nat) : Int) + 2 - 3 := by omega
      rw [hval]
      exact Int.mul_pos hpos hpos
  refine ⟨by omega, by omega, by omega, h2s3_pos, by omega, by omega, by omega⟩
