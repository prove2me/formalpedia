-- Prove2me | solution 1 for PolytopeDiameterCore.sumFin_const
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:01:55.623375+00:00
-- url     : https://prove2.me/submissions/14b2cd98-986b-4b5e-b731-7f9018914baa

import Definitions.hex_c5.hex_57.Def_PolytopeDiameterCore_82FRE5

open PolytopeDiameterCore

theorem solution {n : Nat} (c : Int) :
    sumFin (fun _ : Fin n => c) = (n : Int) * c := by
  induction n with
  | zero => unfold sumFin; simp
  | succ n ih =>
    unfold sumFin; dsimp only; rw [ih]
    have hc : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [hc, Int.add_mul, Int.one_mul]
