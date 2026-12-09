-- Prove2me | solution 1 for HelmGearSNFCore.t11_helm_q_even_n4_n6_n8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:44:57.401738+00:00
-- url     : https://prove2.me/submissions/4b0db086-f6ab-46bc-aff8-dbc2d6e10179

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution :
    4 * 4 * fib 4 = 48 ∧ 4 * 6 * fib 6 = 192 ∧ 4 * 8 * fib 8 = 672 := by decide
