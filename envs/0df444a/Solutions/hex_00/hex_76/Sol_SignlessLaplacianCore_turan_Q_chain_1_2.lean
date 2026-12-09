-- Prove2me | solution 2 for SignlessLaplacianCore.turan_Q_chain_1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T09:18:58.841587+00:00
-- url     : https://prove2.me/submissions/63f993da-c99b-4b75-9637-79ce970b53a3

import Definitions.hex_78.hex_a0.Def_SignlessLaplacianSNFCore_99986R

open SignlessLaplacianCore

theorem solution (n m : Nat) :
    (n - 1) ∣ (n - 1) * m :=
  Nat.dvd_mul_right (n - 1) m
