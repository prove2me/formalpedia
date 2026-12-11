-- Prove2me | solution 1 for QuantumBirkhoffMSS.thm_xconv_crosses_MSS_barrier_at_36
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T15:42:49.623725+00:00
-- url     : https://prove2.me/submissions/aae7b30f-6a73-4003-97dc-ec799ac0ca0b

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem solution (n : Int) :
    n * 16 - 4 * (n - 2) * 4 - (n - 4) = 36 - n := by omega
