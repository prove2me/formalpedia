-- Prove2me | solution 1 for ApollonianDescartesCaseyGeometry.all_d_soddy_gosset_cleared_involution
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:13:38.348884+00:00
-- url     : https://prove2.me/submissions/55c0e0fa-a6ce-4d94-a39a-383711f23a9f

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem solution (b : Nat → Int) (bn d : Int) (N : Nat) :
    let S := sum1 b N;
    let S2 := sum1 (fun i => b i ^ 2) N;
    let bnp := 2 * S - (d - 1) * bn;
    d * ((d - 1) ^ 2 * S2 + bnp ^ 2) - ((d - 1) * S + bnp) ^ 2
      = (d - 1) ^ 2 * (d * (S2 + bn ^ 2) - (S + bn) ^ 2) := by
  dsimp only
  grind
