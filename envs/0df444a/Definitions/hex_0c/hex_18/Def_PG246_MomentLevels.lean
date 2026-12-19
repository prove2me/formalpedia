-- Prove2me | Definitions.hex_0c.hex_18.Def_PG246_MomentLevels
-- name    : PG246_MomentLevels
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:15:39.97538+00:00
-- url     : https://prove2.me/theorems/0c18ae69-a9ea-5868-ae19-f440825eab34
-- title:
--   All 25 indexed levels of the dimension 50 moment recurrence
-- statement:
--   The five indexed trees return the shift, leaf mask, field width, field mask and packed moment table for each level $0\leq j\leq24$ of the recurrence. Indexing the levels makes it possible to reconstruct the final pair and predecessor from the stored tables.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Generated.lean, combined level indexes expanded from the generator.

import Definitions.hex_f2.hex_e0.Def_PG246_FirstLevelsData
import Definitions.hex_e4.hex_5f.Def_PG246_Level2Data
import Definitions.hex_a4.hex_aa.Def_PG246_Level3Data
import Definitions.hex_62.hex_7d.Def_PG246_Level4Data
import Definitions.hex_1e.hex_6c.Def_PG246_Level5Data
import Definitions.hex_4b.hex_d2.Def_PG246_Level6Data
import Definitions.hex_4e.hex_a2.Def_PG246_Level7Data
import Definitions.hex_a0.hex_86.Def_PG246_Level8Data
import Definitions.hex_0f.hex_3a.Def_PG246_Level9Data
import Definitions.hex_ca.hex_3d.Def_PG246_Level10Data
import Definitions.hex_6c.hex_11.Def_PG246_Level11Data
import Definitions.hex_25.hex_c0.Def_PG246_Level12Data
import Definitions.hex_e9.hex_21.Def_PG246_Level13Data
import Definitions.hex_80.hex_85.Def_PG246_Level14Data
import Definitions.hex_8e.hex_28.Def_PG246_Level15Data
import Definitions.hex_c4.hex_e2.Def_PG246_Level16Data
import Definitions.hex_08.hex_b6.Def_PG246_Level17Data
import Definitions.hex_0e.hex_13.Def_PG246_UpperData
import Definitions.hex_e2.hex_8c.Def_PG246_LastLevelsData

/- Aggregated field lookups from Axiom Math, PrimeGapsLib (Apache 2.0). -/
abbrev cert246Data.nilLevelShifts : Lean.RArray Nat := (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf 10) (.branch 2 (.leaf 8) (.leaf 8))) (.branch 4 (.leaf 8) (.branch 5 (.leaf 8) (.leaf 8)))) (.branch 9 (.branch 7 (.leaf 8) (.branch 8 (.leaf 8) (.leaf 8))) (.branch 10 (.leaf 8) (.branch 11 (.leaf 9) (.leaf 9))))) (.branch 18 (.branch 15 (.branch 13 (.leaf 9) (.branch 14 (.leaf 9) (.leaf 9))) (.branch 16 (.leaf 9) (.branch 17 (.leaf 9) (.leaf 9)))) (.branch 21 (.branch 19 (.leaf 9) (.branch 20 (.leaf 9) (.leaf 9))) (.branch 23 (.branch 22 (.leaf 10) (.leaf 10)) (.branch 24 (.leaf 10) (.leaf 10))))))
abbrev cert246Data.nilLevelPmasks : Lean.RArray Nat := (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf 1023) (.branch 2 (.leaf 255) (.leaf 255))) (.branch 4 (.leaf 255) (.branch 5 (.leaf 255) (.leaf 255)))) (.branch 9 (.branch 7 (.leaf 255) (.branch 8 (.leaf 255) (.leaf 255))) (.branch 10 (.leaf 255) (.branch 11 (.leaf 511) (.leaf 511))))) (.branch 18 (.branch 15 (.branch 13 (.leaf 511) (.branch 14 (.leaf 511) (.leaf 511))) (.branch 16 (.leaf 511) (.branch 17 (.leaf 511) (.leaf 511)))) (.branch 21 (.branch 19 (.leaf 511) (.branch 20 (.leaf 511) (.leaf 511))) (.branch 23 (.branch 22 (.leaf 1023) (.leaf 1023)) (.branch 24 (.leaf 1023) (.leaf 1023))))))
abbrev cert246Data.nilLevelWidths : Lean.RArray Nat := (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf 64) (.branch 2 (.leaf 256) (.leaf 256))) (.branch 4 (.leaf 192) (.branch 5 (.leaf 192) (.leaf 192)))) (.branch 9 (.branch 7 (.leaf 192) (.branch 8 (.leaf 192) (.leaf 192))) (.branch 10 (.leaf 192) (.branch 11 (.leaf 128) (.leaf 128))))) (.branch 18 (.branch 15 (.branch 13 (.leaf 128) (.branch 14 (.leaf 128) (.leaf 128))) (.branch 16 (.leaf 128) (.branch 17 (.leaf 128) (.leaf 128)))) (.branch 21 (.branch 19 (.leaf 128) (.branch 20 (.leaf 128) (.leaf 128))) (.branch 23 (.branch 22 (.leaf 64) (.leaf 64)) (.branch 24 (.leaf 64) (.leaf 64))))))
abbrev cert246Data.nilLevelMasks : Lean.RArray Nat := (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf 18446744073709551615) (.branch 2 (.leaf 115792089237316195423570985008687907853269984665640564039457584007913129639935) (.leaf 115792089237316195423570985008687907853269984665640564039457584007913129639935))) (.branch 4 (.leaf 6277101735386680763835789423207666416102355444464034512895) (.branch 5 (.leaf 6277101735386680763835789423207666416102355444464034512895) (.leaf 6277101735386680763835789423207666416102355444464034512895)))) (.branch 9 (.branch 7 (.leaf 6277101735386680763835789423207666416102355444464034512895) (.branch 8 (.leaf 6277101735386680763835789423207666416102355444464034512895) (.leaf 6277101735386680763835789423207666416102355444464034512895))) (.branch 10 (.leaf 6277101735386680763835789423207666416102355444464034512895) (.branch 11 (.leaf 340282366920938463463374607431768211455) (.leaf 340282366920938463463374607431768211455))))) (.branch 18 (.branch 15 (.branch 13 (.leaf 340282366920938463463374607431768211455) (.branch 14 (.leaf 340282366920938463463374607431768211455) (.leaf 340282366920938463463374607431768211455))) (.branch 16 (.leaf 340282366920938463463374607431768211455) (.branch 17 (.leaf 340282366920938463463374607431768211455) (.leaf 340282366920938463463374607431768211455)))) (.branch 21 (.branch 19 (.leaf 340282366920938463463374607431768211455) (.branch 20 (.leaf 340282366920938463463374607431768211455) (.leaf 340282366920938463463374607431768211455))) (.branch 23 (.branch 22 (.leaf 18446744073709551615) (.leaf 18446744073709551615)) (.branch 24 (.leaf 18446744073709551615) (.leaf 18446744073709551615))))))
abbrev cert246Data.nilLevelTrees : Lean.RArray (Lean.RArray Nat) := (.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf cert246Data.nilLevelT0) (.branch 2 (.leaf cert246Data.nilLevelT1) (.leaf cert246Data.nilLevelT2))) (.branch 4 (.leaf cert246Data.nilLevelT3) (.branch 5 (.leaf cert246Data.nilLevelT4) (.leaf cert246Data.nilLevelT5)))) (.branch 9 (.branch 7 (.leaf cert246Data.nilLevelT6) (.branch 8 (.leaf cert246Data.nilLevelT7) (.leaf cert246Data.nilLevelT8))) (.branch 10 (.leaf cert246Data.nilLevelT9) (.branch 11 (.leaf cert246Data.nilLevelT10) (.leaf cert246Data.nilLevelT11))))) (.branch 18 (.branch 15 (.branch 13 (.leaf cert246Data.nilLevelT12) (.branch 14 (.leaf cert246Data.nilLevelT13) (.leaf cert246Data.nilLevelT14))) (.branch 16 (.leaf cert246Data.nilLevelT15) (.branch 17 (.leaf cert246Data.nilLevelT16) (.leaf cert246Data.nilLevelT17)))) (.branch 21 (.branch 19 (.leaf cert246Data.nilLevelT18) (.branch 20 (.leaf cert246Data.nilLevelT19) (.leaf cert246Data.nilLevelT20))) (.branch 23 (.branch 22 (.leaf cert246Data.nilLevelT21) (.leaf cert246Data.nilLevelT22)) (.branch 24 (.leaf cert246Data.nilLevelT23) (.leaf cert246Data.nilLevelT24))))))


