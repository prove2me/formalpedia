-- Prove2me | solution 2 for SignlessLaplacianCore.odd_prism_Q_chain
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:22:18.387367+00:00
-- url     : https://prove2.me/submissions/fc18dcdc-ae07-49ed-b0aa-b8548272bdb9

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (k : Nat) :
    chebU k ∣ 24 * chebU k :=
  Nat.dvd_mul_left (chebU k) 24
