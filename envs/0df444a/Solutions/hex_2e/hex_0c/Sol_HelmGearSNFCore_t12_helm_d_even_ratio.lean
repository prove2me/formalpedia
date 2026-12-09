-- Prove2me | solution 1 for HelmGearSNFCore.t12_helm_d_even_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:45:08.948727+00:00
-- url     : https://prove2.me/submissions/75e157db-55dd-479f-a4c9-ed98e79d40e1

import Definitions.hex_61.hex_98.Def_HelmGearSNFCore_85MSNT

open HelmGearSNFCore

theorem solution (n : Nat) : 3 * n = n + 2 * n := by omega
