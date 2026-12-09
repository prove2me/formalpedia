-- Prove2me | solution 1 for HelmGearSNFCore.t09_gear_even_chebU_values
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:44:29.679605+00:00
-- url     : https://prove2.me/submissions/4e3fc78e-690f-402f-9d72-23a0d132062b

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution :
    chebUPrev 2 = 4 ∧ chebUPrev 3 = 15 ∧ chebUPrev 4 = 56 ∧ chebUPrev 5 = 209 := by decide
