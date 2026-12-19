-- Prove2me | Definitions.hex_4b.hex_d2.Def_PG246_Level6Data
-- name    : PG246_Level6Data
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:11:38.552967+00:00
-- url     : https://prove2.me/theorems/4bd268c4-f34a-58bc-b135-25f539d937b9
-- title:
--   Packed moment values at level 6 for dimension 50
-- statement:
--   The table and field parameters encode the values at level $6$ of the moment recurrence for pairs of $272$ signatures in the enlarged simplex certificate.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, packed tree for level 6 extracted locally in hexadecimal.

import Definitions.hex_5d.hex_1d.Def_PG246_Level6PartLL
import Definitions.hex_5c.hex_66.Def_PG246_Level6PartLR
import Definitions.hex_2d.hex_d2.Def_PG246_Level6PartRL
import Definitions.hex_dc.hex_f6.Def_PG246_Level6PartRR
set_option maxRecDepth 8192
abbrev cert246Data.nilLevelShift6 : Nat := 8
abbrev cert246Data.nilLevelPmask6 : Nat := 255
abbrev cert246Data.nilLevelWidth6 : Nat := 192
abbrev cert246Data.nilLevelMask6 : Nat := 6277101735386680763835789423207666416102355444464034512895
def cert246Data.nilLevelT6 : Lean.RArray Nat := (.branch 73 (.branch 36 cert246Data.momentPart6_LL cert246Data.momentPart6_LR) (.branch 109 cert246Data.momentPart6_RL cert246Data.momentPart6_RR))


