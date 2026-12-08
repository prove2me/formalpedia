-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.corona_empty_edge_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:25:16.263074+00:00
-- url     : https://prove2.me/submissions/0d93b229-fc2e-4948-b6e7-c167d553e0b6

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution (eG n m : Nat) :
    eG + n * m = n * m + eG := Nat.add_comm eG (n * m)
