-- Prove2me | solution 1 for HelmGearSNFCore.t07_fib_even_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:43:56.809619+00:00
-- url     : https://prove2.me/submissions/68571634-ac37-453a-9519-3336ef047fdf

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution :
    fib 4 = 3 ∧ fib 6 = 8 ∧ fib 8 = 21 ∧ fib 10 = 55 := by decide
