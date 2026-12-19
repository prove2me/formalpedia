-- Prove2me | Definitions.hex_c2.hex_bd.Def_PG246_PairTable
-- name    : PG246_PairTable
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:32:21.077266+00:00
-- url     : https://prove2.me/theorems/c2bda5a3-4602-5e6b-9844-5d1307a998bd
-- title:
--   Packed pair table for dimension 50 moment checks
-- statement:
--   Joining eight subtrees restores the original packed table of pair data used in the dimension $50$ moment calculation.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, pairT reassembled in its original tree shape.

import Definitions.hex_d3.hex_3e.Def_PG246_PairHexBlock1
import Definitions.hex_f6.hex_88.Def_PG246_PairHexBlock2
import Definitions.hex_0a.hex_c3.Def_PG246_PairHexBlock3
import Definitions.hex_ca.hex_ac.Def_PG246_PairHexBlock4
import Definitions.hex_f4.hex_81.Def_PG246_PairHexBlock5
import Definitions.hex_07.hex_e3.Def_PG246_PairHexBlock6
import Definitions.hex_f1.hex_15.Def_PG246_PairHexBlock7
import Definitions.hex_14.hex_67.Def_PG246_PairHexBlock8
def cert246Data.pairT : Lean.RArray Nat := (.branch 145 (.branch 72 (.branch 36 cert246Data.pairBlock1 cert246Data.pairBlock2) (.branch 108 cert246Data.pairBlock3 cert246Data.pairBlock4)) (.branch 218 (.branch 181 cert246Data.pairBlock5 cert246Data.pairBlock6) (.branch 254 cert246Data.pairBlock7 cert246Data.pairBlock8)))


