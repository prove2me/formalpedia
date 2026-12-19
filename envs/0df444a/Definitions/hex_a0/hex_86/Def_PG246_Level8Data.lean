-- Prove2me | Definitions.hex_a0.hex_86.Def_PG246_Level8Data
-- name    : PG246_Level8Data
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:10:12.195681+00:00
-- url     : https://prove2.me/theorems/a086afd0-3680-52c4-b8ca-81e1920b0b58
-- title:
--   Packed moment values at level 8 for dimension 50
-- statement:
--   The table and field parameters encode the values at level $8$ of the moment recurrence for pairs of $272$ signatures in the enlarged simplex certificate.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, packed tree for level 8 extracted locally in hexadecimal.

import Definitions.hex_06.hex_20.Def_PG246_Level8PartLL
import Definitions.hex_76.hex_6a.Def_PG246_Level8PartLR
import Definitions.hex_27.hex_82.Def_PG246_Level8PartRL
import Definitions.hex_62.hex_0d.Def_PG246_Level8PartRR
set_option maxRecDepth 8192
abbrev cert246Data.nilLevelShift8 : Nat := 8
abbrev cert246Data.nilLevelPmask8 : Nat := 255
abbrev cert246Data.nilLevelWidth8 : Nat := 192
abbrev cert246Data.nilLevelMask8 : Nat := 6277101735386680763835789423207666416102355444464034512895
def cert246Data.nilLevelT8 : Lean.RArray Nat := (.branch 73 (.branch 36 cert246Data.momentPart8_LL cert246Data.momentPart8_LR) (.branch 109 cert246Data.momentPart8_RL cert246Data.momentPart8_RR))


