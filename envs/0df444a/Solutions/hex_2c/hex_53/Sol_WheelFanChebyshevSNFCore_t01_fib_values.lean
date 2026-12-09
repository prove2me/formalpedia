-- Prove2me | solution 1 for WheelFanChebyshevSNFCore.t01_fib_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T23:28:04.580618+00:00
-- url     : https://prove2.me/submissions/5f253107-2ec8-4af0-9005-96eb8752c823

import Definitions.hex_79.hex_ef.Def_WheelFanChebyshevSNFCore_90TVDN

open WheelFanChebyshevSNFCore

theorem solution :
    fib 4 = 3 ∧ fib 6 = 8 ∧ fib 8 = 21 ∧ fib 10 = 55 ∧ fib 12 = 144 := by decide
