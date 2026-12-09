-- Prove2me | solution 1 for MatrixFormsSNFCore.t10_qminus1_coprime_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T07:26:53.462526+00:00
-- url     : https://prove2.me/submissions/53e769d5-dcae-4a5d-8b59-52b5cfff37c1

import Definitions.hex_d2.hex_6c.Def_MatrixFormsSNFCore_9SD89A

open MatrixFormsSNFCore

theorem solution (q e : Nat) (he : e >= 1) :
    q ^ e >= q := Nat.le_self_pow (by omega) q
