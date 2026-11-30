-- Prove2me | solution 2 for IntMul.Kappa.R8.Bit.Oppbank.FB0_ex
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Ethan Cheung Wang
-- created : 2026-10-28T17:19:01.472715+00:00
-- url     : https://prove2.me/submissions/74421852-6eca-4045-8511-877ce13525a5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_25.hex_41.Def_IntMul_Kappa_R6_Defs4
import Definitions.hex_13.hex_51.Def_IntMul_Kappa_R8_Data_BitOppbankPnd
import Definitions.hex_cb.hex_08.Def_IntMul_Kappa_R8_Data_BitOppbankNetFB
import Theorems.hex_a2.hex_f6.Thm_IntMul_Kappa_R6_Bit_NB_flagBasis
import Theorems.hex_80.hex_e0.Thm_IntMul_Kappa_R8_Bit_Oppbank_hPis0
import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix
open scoped Kronecker
open IntMul.Kappa.R6.Bit
open IntMul.Kappa.R6.Bit.NB
open IntMul.Kappa.R8.Bit.Oppbank.Pnd
open IntMul.Kappa.R8.Bit.Oppbank.NetFB
open IntMul.Kappa.R8.Bit.Oppbank

theorem solution : ∃ S Sinv, FB0 S Sinv :=
  flagBasis Lab0 hLab0 Pis0 hPis0
