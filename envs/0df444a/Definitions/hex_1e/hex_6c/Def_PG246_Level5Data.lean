-- Prove2me | Definitions.hex_1e.hex_6c.Def_PG246_Level5Data
-- name    : PG246_Level5Data
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:10:46.386691+00:00
-- url     : https://prove2.me/theorems/1e6c544c-d0fc-5dac-b17d-f90c233a44d3
-- title:
--   Packed moment values at level 5 for dimension 50
-- statement:
--   The table and field parameters encode the values at level $5$ of the moment recurrence for pairs of $272$ signatures in the enlarged simplex certificate.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, packed tree for level 5 extracted locally in hexadecimal.

import Definitions.hex_92.hex_32.Def_PG246_Level5PartLL
import Definitions.hex_27.hex_3b.Def_PG246_Level5PartLR
import Definitions.hex_aa.hex_54.Def_PG246_Level5PartRL
import Definitions.hex_ac.hex_fe.Def_PG246_Level5PartRR
set_option maxRecDepth 8192
abbrev cert246Data.nilLevelShift5 : Nat := 8
abbrev cert246Data.nilLevelPmask5 : Nat := 255
abbrev cert246Data.nilLevelWidth5 : Nat := 192
abbrev cert246Data.nilLevelMask5 : Nat := 6277101735386680763835789423207666416102355444464034512895
def cert246Data.nilLevelT5 : Lean.RArray Nat := (.branch 73 (.branch 36 cert246Data.momentPart5_LL cert246Data.momentPart5_LR) (.branch 109 cert246Data.momentPart5_RL cert246Data.momentPart5_RR))


