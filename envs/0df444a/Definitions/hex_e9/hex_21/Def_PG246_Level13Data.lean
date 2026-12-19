-- Prove2me | Definitions.hex_e9.hex_21.Def_PG246_Level13Data
-- name    : PG246_Level13Data
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:13:03.42147+00:00
-- url     : https://prove2.me/theorems/e921e596-f43d-5f6c-a94c-e76846ef992c
-- title:
--   Packed moment values at level 13 for dimension 50
-- statement:
--   The table and field parameters encode the values at level $13$ of the moment recurrence for pairs of $272$ signatures in the enlarged simplex certificate.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, packed tree for level 13 extracted locally in hexadecimal.

import Definitions.hex_85.hex_e5.Def_PG246_Level13PartL
import Definitions.hex_ef.hex_27.Def_PG246_Level13PartR
set_option maxRecDepth 8192
abbrev cert246Data.nilLevelShift13 : Nat := 9
abbrev cert246Data.nilLevelPmask13 : Nat := 511
abbrev cert246Data.nilLevelWidth13 : Nat := 128
abbrev cert246Data.nilLevelMask13 : Nat := 340282366920938463463374607431768211455
def cert246Data.nilLevelT13 : Lean.RArray Nat := (.branch 36 cert246Data.momentPart13_L cert246Data.momentPart13_R)


