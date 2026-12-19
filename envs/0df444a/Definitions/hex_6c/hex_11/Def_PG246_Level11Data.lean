-- Prove2me | Definitions.hex_6c.hex_11.Def_PG246_Level11Data
-- name    : PG246_Level11Data
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:15:01.086651+00:00
-- url     : https://prove2.me/theorems/6c11c70a-dfaf-5c89-9917-48fa661852c9
-- title:
--   Packed moment values at level 11 for dimension 50
-- statement:
--   The table and field parameters encode the values at level $11$ of the moment recurrence for pairs of $272$ signatures in the enlarged simplex certificate.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, packed tree for level 11 extracted locally in hexadecimal.

import Definitions.hex_09.hex_bf.Def_PG246_Level11PartL
import Definitions.hex_0e.hex_65.Def_PG246_Level11PartRL
import Definitions.hex_8d.hex_6a.Def_PG246_Level11PartRR
set_option maxRecDepth 8192
abbrev cert246Data.nilLevelShift11 : Nat := 9
abbrev cert246Data.nilLevelPmask11 : Nat := 511
abbrev cert246Data.nilLevelWidth11 : Nat := 128
abbrev cert246Data.nilLevelMask11 : Nat := 340282366920938463463374607431768211455
def cert246Data.nilLevelT11 : Lean.RArray Nat := (.branch 36 cert246Data.momentPart11_L (.branch 54 cert246Data.momentPart11_RL cert246Data.momentPart11_RR))


