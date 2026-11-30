-- Prove2me | solution 1 for OAI.Laughlin.Certificate.source_error_21_11_13_s50
-- status  : ACCEPTED   (prove)
-- author  : @Nihal
-- created : 2026-11-01T10:56:50.018505+00:00
-- url     : https://prove2.me/submissions/301a0bc5-33ea-4d34-9e90-98fe7dfa73c3

import Mathlib
import Definitions.hex_01.hex_e5.Def_OAIQ050L010

open OAI.Laughlin.Certificate

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

theorem solution : Y 21 11 13 = (17633221184266489332531/640000000000 : ℚ) :=
  by
  have hU0 : U 1 8 0 0 = 0 := by decide
  have hU1 : U 1 8 1 0 = 0 := by decide
  have hU2 : U 1 8 1 1 = 0 := by decide
  have hU3 : U 1 8 2 0 = 0 := by decide
  have hU4 : U 1 8 2 1 = 0 := by decide
  have hU5 : U 1 8 2 2 = 0 := by decide
  have hU6 : U 1 8 3 0 = 0 := by decide
  have hU7 : U 1 8 3 1 = 0 := by decide
  have hU8 : U 1 8 3 2 = 0 := by decide
  have hU9 : U 1 8 3 3 = 0 := by decide
  have hU10 : U 1 8 4 1 = 0 := by decide
  have hU11 : U 1 8 4 2 = 0 := by decide
  have hU12 : U 1 8 4 3 = 0 := by decide
  have hU13 : U 1 8 4 4 = 0 := by decide
  have hU14 : U 1 8 5 2 = 0 := by decide
  have hU15 : U 1 8 5 3 = 0 := by decide
  have hU16 : U 1 8 5 4 = 0 := by decide
  have hU17 : U 1 8 5 5 = 0 := by decide
  have hU18 : U 1 8 6 3 = 0 := by decide
  have hU19 : U 1 8 6 4 = 0 := by decide
  have hU20 : U 1 8 6 5 = 0 := by decide
  have hU21 : U 1 8 6 6 = 0 := by decide
  have hU22 : U 1 8 7 4 = 0 := by decide
  have hU23 : U 1 8 7 5 = 0 := by decide
  have hU24 : U 1 8 7 6 = 0 := by decide
  have hU25 : U 1 8 7 7 = 0 := by decide
  have hU26 : U 1 8 8 5 = -56 := by decide
  have hU27 : U 1 8 8 6 = 28 := by decide
  have hU28 : U 1 8 8 7 = -8 := by decide
  have hU29 : U 1 8 10 7 = -8 := by decide
  have hU30 : U 1 10 0 0 = 0 := by decide
  have hU31 : U 1 10 1 0 = 0 := by decide
  have hU32 : U 1 10 1 1 = 0 := by decide
  have hU33 : U 1 10 2 0 = 0 := by decide
  have hU34 : U 1 10 2 1 = 0 := by decide
  have hU35 : U 1 10 2 2 = 0 := by decide
  have hU36 : U 1 10 3 0 = 0 := by decide
  have hU37 : U 1 10 3 1 = 0 := by decide
  have hU38 : U 1 10 3 2 = 0 := by decide
  have hU39 : U 1 10 3 3 = 0 := by decide
  have hU40 : U 1 10 4 0 = 0 := by decide
  have hU41 : U 1 10 4 1 = 0 := by decide
  have hU42 : U 1 10 4 2 = 0 := by decide
  have hU43 : U 1 10 4 3 = 0 := by decide
  have hU44 : U 1 10 4 4 = 0 := by decide
  have hU45 : U 1 10 5 0 = 0 := by decide
  have hU46 : U 1 10 5 1 = 0 := by decide
  have hU47 : U 1 10 5 2 = 0 := by decide
  have hU48 : U 1 10 5 3 = 0 := by decide
  have hU49 : U 1 10 5 4 = 0 := by decide
  have hU50 : U 1 10 5 5 = 0 := by decide
  have hU51 : U 1 10 6 1 = 0 := by decide
  have hU52 : U 1 10 6 2 = 0 := by decide
  have hU53 : U 1 10 6 3 = 0 := by decide
  have hU54 : U 1 10 6 4 = 0 := by decide
  have hU55 : U 1 10 6 5 = 0 := by decide
  have hU56 : U 1 10 6 6 = 0 := by decide
  have hU57 : U 1 10 7 2 = 0 := by decide
  have hU58 : U 1 10 7 3 = 0 := by decide
  have hU59 : U 1 10 7 4 = 0 := by decide
  have hU60 : U 1 10 7 5 = 0 := by decide
  have hU61 : U 1 10 7 6 = 0 := by decide
  have hU62 : U 1 10 7 7 = 0 := by decide
  have hU63 : U 1 10 8 3 = 0 := by decide
  have hU64 : U 1 10 8 4 = 0 := by decide
  have hU65 : U 1 10 8 5 = 0 := by decide
  have hU66 : U 1 10 8 6 = 0 := by decide
  have hU67 : U 1 10 8 7 = 0 := by decide
  have hU68 : U 1 10 9 4 = 0 := by decide
  have hU69 : U 1 10 9 5 = 0 := by decide
  have hU70 : U 1 10 9 6 = 0 := by decide
  have hU71 : U 1 10 9 7 = 0 := by decide
  have hU72 : U 1 10 10 5 = -252 := by decide
  have hU73 : U 1 10 10 6 = 210 := by decide
  have hU74 : U 1 10 10 7 = -120 := by decide
  have hU75 : U 1 10 12 7 = 48 := by decide
  have hU76 : U 1 11 11 3 = 165 := by decide
  have hU77 : U 1 11 11 4 = -330 := by decide
  have hU78 : U 1 11 11 5 = 462 := by decide
  have hU79 : U 1 11 11 6 = -462 := by decide
  have hU80 : U 1 11 11 7 = 330 := by decide
  have hU81 : U 1 11 11 8 = -165 := by decide
  have hU82 : U 1 11 12 4 = -165 := by decide
  have hU83 : U 1 11 12 5 = 132 := by decide
  have hU84 : U 1 11 12 6 = 0 := by decide
  have hU85 : U 1 11 12 7 = -132 := by decide
  have hU86 : U 1 11 12 8 = 165 := by decide
  have hU87 : U 1 11 13 5 = -33 := by decide
  have hU88 : U 1 11 13 6 = 132 := by decide
  have hU89 : U 1 11 13 7 = -132 := by decide
  have hU90 : U 1 11 13 8 = 33 := by decide
  have hU91 : U 1 11 14 6 = 99 := by decide
  have hU92 : U 1 11 14 7 = 0 := by decide
  have hU93 : U 1 11 14 8 = -99 := by decide
  have hU94 : U 1 11 15 7 = 99 := by decide
  have hU95 : U 1 11 15 8 = -99 := by decide
  have hU96 : U 1 11 16 8 = 0 := by decide
  have hU97 : U 1 13 13 5 = 1287 := by decide
  have hU98 : U 1 13 13 6 = -1716 := by decide
  have hU99 : U 1 13 13 7 = 1716 := by decide
  have hU100 : U 1 13 13 8 = -1287 := by decide
  have hU101 : U 1 13 14 6 = -429 := by decide
  have hU102 : U 1 13 14 7 = 0 := by decide
  have hU103 : U 1 13 14 8 = 429 := by decide
  have hU104 : U 1 13 15 7 = -429 := by decide
  have hU105 : U 1 13 15 8 = 429 := by decide
  have hU106 : U 1 13 16 8 = 0 := by decide
  simp only [OAI.Laughlin.Certificate.Y, OAI.Laughlin.Certificate.rows,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [OAI.Laughlin.Certificate.yRow,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  simp only [OAI.Laughlin.Certificate.yEntry, OAI.Laughlin.Certificate.V]
  simp only [hU0, hU1, hU2, hU3, hU4, hU5, hU6, hU7, hU8, hU9, hU10, hU11, hU12, hU13, hU14, hU15, hU16, hU17, hU18, hU19, hU20, hU21, hU22, hU23, hU24, hU25, hU26, hU27, hU28, hU29, hU30, hU31, hU32, hU33, hU34, hU35, hU36, hU37, hU38, hU39, hU40, hU41, hU42, hU43, hU44, hU45, hU46, hU47, hU48, hU49, hU50, hU51, hU52, hU53, hU54, hU55, hU56, hU57, hU58, hU59, hU60, hU61, hU62, hU63, hU64, hU65, hU66, hU67, hU68, hU69, hU70, hU71, hU72, hU73, hU74, hU75, hU76, hU77, hU78, hU79, hU80, hU81, hU82, hU83, hU84, hU85, hU86, hU87, hU88, hU89, hU90, hU91, hU92, hU93, hU94, hU95, hU96, hU97, hU98, hU99, hU100, hU101, hU102, hU103, hU104, hU105, hU106]
  norm_num
