-- Prove2me | solution 1 for CartesianChebyshevSNFCore.grid_nullity_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:38:24.959483+00:00
-- url     : https://prove2.me/submissions/0062084d-1e05-45f1-ae31-1bdf3b718477

import Definitions.hex_0f.hex_2b.Def_CartesianChebyshevSNFCore_8TQA96

open CartesianChebyshevSNFCore

theorem solution (a b : Nat) :
    Nat.gcd (a + 1) (b + 1) - 1 <= min a b := by
  have h1 : Nat.gcd (a + 1) (b + 1) <= a + 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _)
  have h2 : Nat.gcd (a + 1) (b + 1) <= b + 1 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  omega
