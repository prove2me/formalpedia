-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t07_wheel_lap_exp_balance
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:29:34.480938+00:00
-- url     : https://prove2.me/submissions/9450a260-57e3-4b5d-a50a-986f49d5a6c6

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution (n : Nat) (hn : n >= 2) :
    (n - 2) + 1 + 1 + 1 = n + 1 := by omega
