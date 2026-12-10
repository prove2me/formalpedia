-- Prove2me | solution 1 for LatinSquareMOLSSNFCore.t11_knet_degree
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:12:59.740243+00:00
-- url     : https://prove2.me/submissions/0876e449-3336-4d78-ba19-63b5673819bd

import Definitions.hex_74.hex_3d.Def_LatinSquareMOLSSNFCore_982R6P

open LatinSquareMOLSSNFCore

theorem solution (k n : Nat) (hk : k * (n - 1) ≤ n * n - 1) :
    k * (n - 1) + (n * n - 1 - k * (n - 1)) = n * n - 1 := by
  omega
