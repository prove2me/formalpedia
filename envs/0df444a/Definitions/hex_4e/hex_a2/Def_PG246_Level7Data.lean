-- Prove2me | Definitions.hex_4e.hex_a2.Def_PG246_Level7Data
-- name    : PG246_Level7Data
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:49:33.324319+00:00
-- url     : https://prove2.me/theorems/4ea23755-b26d-5232-9409-205d17bd05b8
-- title:
--   Packed moment values at level 7 for dimension 50
-- statement:
--   The table and field parameters encode the values at level $7$ of the moment recurrence for pairs of $272$ signatures in the enlarged simplex certificate.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, packed tree for level 7 extracted locally in hexadecimal.

import Definitions.hex_04.hex_76.Def_PG246_Level7PartLL
import Definitions.hex_51.hex_bb.Def_PG246_Level7PartLR
import Definitions.hex_df.hex_78.Def_PG246_Level7PartRL
import Definitions.hex_0b.hex_ca.Def_PG246_Level7PartRR
set_option maxRecDepth 8192
abbrev cert246Data.nilLevelShift7 : Nat := 8
abbrev cert246Data.nilLevelPmask7 : Nat := 255
abbrev cert246Data.nilLevelWidth7 : Nat := 192
abbrev cert246Data.nilLevelMask7 : Nat := 6277101735386680763835789423207666416102355444464034512895
def cert246Data.nilLevelT7 : Lean.RArray Nat := (.branch 73 (.branch 36 cert246Data.momentPart7_LL cert246Data.momentPart7_LR) (.branch 109 cert246Data.momentPart7_RL cert246Data.momentPart7_RR))


