-- Prove2me | Definitions.hex_25.hex_c0.Def_PG246_Level12Data
-- name    : PG246_Level12Data
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:14:05.622285+00:00
-- url     : https://prove2.me/theorems/25c0903c-99c5-51bb-8c77-e9172e724acc
-- title:
--   Packed moment values at level 12 for dimension 50
-- statement:
--   The table and field parameters encode the values at level $12$ of the moment recurrence for pairs of $272$ signatures in the enlarged simplex certificate.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, packed tree for level 12 extracted locally in hexadecimal.

import Definitions.hex_39.hex_24.Def_PG246_Level12PartL
import Definitions.hex_21.hex_37.Def_PG246_Level12PartRL
import Definitions.hex_95.hex_f6.Def_PG246_Level12PartRR
set_option maxRecDepth 8192
abbrev cert246Data.nilLevelShift12 : Nat := 9
abbrev cert246Data.nilLevelPmask12 : Nat := 511
abbrev cert246Data.nilLevelWidth12 : Nat := 128
abbrev cert246Data.nilLevelMask12 : Nat := 340282366920938463463374607431768211455
def cert246Data.nilLevelT12 : Lean.RArray Nat := (.branch 36 cert246Data.momentPart12_L (.branch 54 cert246Data.momentPart12_RL cert246Data.momentPart12_RR))


