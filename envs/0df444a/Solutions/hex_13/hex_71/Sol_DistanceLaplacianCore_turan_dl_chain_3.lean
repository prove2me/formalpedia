-- Prove2me | solution 1 for DistanceLaplacianCore.turan_dl_chain_3
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:58:07.162947+00:00
-- url     : https://prove2.me/submissions/77dee172-f203-4dc4-82ce-8645cf67eeb1

import Definitions.hex_ca.hex_67.Def_DistanceLaplacianSNFCore_9N6RBP

open DistanceLaplacianCore

theorem solution (k m : Nat) :
    (m * m * (k + 1)) ∣ (k * (m * m * (k + 1))) :=
  Nat.dvd_mul_left (m * m * (k + 1)) k
