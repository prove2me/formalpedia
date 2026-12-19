-- Prove2me | Definitions.hex_0f.hex_3a.Def_PG246_Level9Data
-- name    : PG246_Level9Data
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:12:56.031878+00:00
-- url     : https://prove2.me/theorems/0f3a9c5b-ed7e-5ac1-b6bc-e73f49794e48
-- title:
--   Packed moment values at level 9 for dimension 50
-- statement:
--   The table and field parameters encode the values at level $9$ of the moment recurrence for pairs of $272$ signatures in the enlarged simplex certificate.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, packed tree for level 9 extracted locally in hexadecimal.

import Definitions.hex_8b.hex_2e.Def_PG246_Level9PartLL
import Definitions.hex_34.hex_26.Def_PG246_Level9PartLR
import Definitions.hex_b4.hex_4e.Def_PG246_Level9PartRL
import Definitions.hex_7e.hex_29.Def_PG246_Level9PartRR
set_option maxRecDepth 8192
abbrev cert246Data.nilLevelShift9 : Nat := 8
abbrev cert246Data.nilLevelPmask9 : Nat := 255
abbrev cert246Data.nilLevelWidth9 : Nat := 192
abbrev cert246Data.nilLevelMask9 : Nat := 6277101735386680763835789423207666416102355444464034512895
def cert246Data.nilLevelT9 : Lean.RArray Nat := (.branch 73 (.branch 36 cert246Data.momentPart9_LL cert246Data.momentPart9_LR) (.branch 109 cert246Data.momentPart9_RL cert246Data.momentPart9_RR))


