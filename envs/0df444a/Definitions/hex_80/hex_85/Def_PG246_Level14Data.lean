-- Prove2me | Definitions.hex_80.hex_85.Def_PG246_Level14Data
-- name    : PG246_Level14Data
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:12:11.140279+00:00
-- url     : https://prove2.me/theorems/80858894-86e0-5c61-81c6-e921af661cc5
-- title:
--   Packed moment values at level 14 for dimension 50
-- statement:
--   The table and field parameters encode the values at level $14$ of the moment recurrence for pairs of $272$ signatures in the enlarged simplex certificate.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, packed tree for level 14 extracted locally in hexadecimal.

import Definitions.hex_91.hex_ab.Def_PG246_Level14PartL
import Definitions.hex_09.hex_fc.Def_PG246_Level14PartR
set_option maxRecDepth 8192
abbrev cert246Data.nilLevelShift14 : Nat := 9
abbrev cert246Data.nilLevelPmask14 : Nat := 511
abbrev cert246Data.nilLevelWidth14 : Nat := 128
abbrev cert246Data.nilLevelMask14 : Nat := 340282366920938463463374607431768211455
def cert246Data.nilLevelT14 : Lean.RArray Nat := (.branch 36 cert246Data.momentPart14_L cert246Data.momentPart14_R)


