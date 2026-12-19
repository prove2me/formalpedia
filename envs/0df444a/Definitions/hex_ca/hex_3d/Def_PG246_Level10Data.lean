-- Prove2me | Definitions.hex_ca.hex_3d.Def_PG246_Level10Data
-- name    : PG246_Level10Data
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:13:58.149916+00:00
-- url     : https://prove2.me/theorems/ca3d9986-1635-5a69-9a68-446c8b4f6d2c
-- title:
--   Packed moment values at level 10 for dimension 50
-- statement:
--   The table and field parameters encode the values at level $10$ of the moment recurrence for pairs of $272$ signatures in the enlarged simplex certificate.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, packed tree for level 10 extracted locally in hexadecimal.

import Definitions.hex_69.hex_09.Def_PG246_Level10PartLL
import Definitions.hex_cd.hex_6e.Def_PG246_Level10PartLR
import Definitions.hex_61.hex_4d.Def_PG246_Level10PartRL
import Definitions.hex_af.hex_8d.Def_PG246_Level10PartRR
set_option maxRecDepth 8192
abbrev cert246Data.nilLevelShift10 : Nat := 9
abbrev cert246Data.nilLevelPmask10 : Nat := 511
abbrev cert246Data.nilLevelWidth10 : Nat := 128
abbrev cert246Data.nilLevelMask10 : Nat := 340282366920938463463374607431768211455
def cert246Data.nilLevelT10 : Lean.RArray Nat := (.branch 36 (.branch 18 cert246Data.momentPart10_LL cert246Data.momentPart10_LR) (.branch 54 cert246Data.momentPart10_RL cert246Data.momentPart10_RR))


