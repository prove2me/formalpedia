-- Prove2me | solution 1 for IntMul.Kappa.R8.bitNetR8_mom
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-21T05:25:38.271989+00:00
-- url     : https://prove2.me/submissions/c504eb41-1312-46cf-a073-ccb4cb46615c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_cc.hex_ca.Def_IntMul_Kappa_RG_Defs
import Definitions.hex_5b.hex_d6.Def_IntMul_KappaJainData
import Theorems.hex_fe.hex_fc.Thm_IntMul_Kappa_R8_bitNetR7plain_mom
import Theorems.hex_b4.hex_0c.Thm_IntMul_Kappa_R8_Bit_oppbank_mom_of_plain

set_option autoImplicit false
set_option relaxedAutoImplicit false

open IntMul.Kappa IntMul.Kappa.R6.Bit IntMul.Kappa.R8 IntMul.Kappa.R8.Bit

/-- Round-eight bit moment network via opposite-bank recompile of the round-seven plain witness. -/
theorem solution : BitNetMomStmtG 104719230 529 Jain.bitR8 :=
  oppbank_mom_of_plain bitNetR7plain_mom
