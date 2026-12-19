-- Prove2me | Definitions.hex_8e.hex_28.Def_PG246_Level15Data
-- name    : PG246_Level15Data
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:11:24.472761+00:00
-- url     : https://prove2.me/theorems/8e28a84b-c5c9-547d-878a-56ddb9c4274e
-- title:
--   Packed moment values at level 15 for dimension 50
-- statement:
--   The table and field parameters encode the values at level $15$ of the moment recurrence for pairs of $272$ signatures in the enlarged simplex certificate.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, packed tree for level 15 extracted locally in hexadecimal.

import Definitions.hex_b1.hex_ec.Def_PG246_Level15PartL
import Definitions.hex_73.hex_1c.Def_PG246_Level15PartR
set_option maxRecDepth 8192
abbrev cert246Data.nilLevelShift15 : Nat := 9
abbrev cert246Data.nilLevelPmask15 : Nat := 511
abbrev cert246Data.nilLevelWidth15 : Nat := 128
abbrev cert246Data.nilLevelMask15 : Nat := 340282366920938463463374607431768211455
def cert246Data.nilLevelT15 : Lean.RArray Nat := (.branch 36 cert246Data.momentPart15_L cert246Data.momentPart15_R)


