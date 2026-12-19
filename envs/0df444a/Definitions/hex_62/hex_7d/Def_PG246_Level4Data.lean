-- Prove2me | Definitions.hex_62.hex_7d.Def_PG246_Level4Data
-- name    : PG246_Level4Data
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:54:45.192149+00:00
-- url     : https://prove2.me/theorems/627d7b26-d70a-50bd-a213-6474aee35a55
-- title:
--   Packed moment values at level 4 for dimension 50
-- statement:
--   The table and field parameters encode the values at level $4$ of the moment recurrence for pairs of $272$ signatures in the enlarged simplex certificate.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, packed tree for level 4 extracted locally in hexadecimal.

import Definitions.hex_ed.hex_01.Def_PG246_Level4PartLL
import Definitions.hex_bd.hex_da.Def_PG246_Level4PartLR
import Definitions.hex_4e.hex_24.Def_PG246_Level4PartR
set_option maxRecDepth 8192
abbrev cert246Data.nilLevelShift4 : Nat := 8
abbrev cert246Data.nilLevelPmask4 : Nat := 255
abbrev cert246Data.nilLevelWidth4 : Nat := 192
abbrev cert246Data.nilLevelMask4 : Nat := 6277101735386680763835789423207666416102355444464034512895
def cert246Data.nilLevelT4 : Lean.RArray Nat := (.branch 73 (.branch 36 cert246Data.momentPart4_LL cert246Data.momentPart4_LR) cert246Data.momentPart4_R)


