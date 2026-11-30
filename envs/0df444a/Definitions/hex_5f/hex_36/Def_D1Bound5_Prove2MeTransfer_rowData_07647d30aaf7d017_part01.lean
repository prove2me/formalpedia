-- Prove2me | Definitions.hex_5f.hex_36.Def_D1Bound5_Prove2MeTransfer_rowData_07647d30aaf7d017_part01
-- name    : D1Bound5_Prove2MeTransfer_rowData_07647d30aaf7d017_part01
-- status  : Definition
-- author  : @tp
-- created : 2026-10-23T23:08:41.971449+00:00
-- url     : https://prove2.me/theorems/5f36c9af-c74d-485a-ac1a-1d95c7cb6bb1
-- title:
--   Finite row table 6, left part 1
-- statement:
--   Consecutive rows 1–159 of the original left finite certificate table. The two parts concatenate to the exact original list of pairs consisting of a natural number and a list of natural numbers.
-- source:
--   D1Bound5/SmallPairLightData6LeftRows.lean, lines 8-667, SHA-256 8ca1557e7060232b8139c4cd9be0222e4cb65acda6714c373db1dda7343bb1e1. Project: https://github.com/tomislav-math/d1-bound5-lean. Exact row slice 1-159; normalized original literal SHA-256 07647d30aaf7d017c4448afbabb61d2080e95722b82eb4556cc4f9da63afd68e.

import Definitions.hex_a1.hex_25.Def_D1Bound5_Prove2MeTransfer_scannerSlice_ac776017aa47deca4e88
import Definitions.hex_13.hex_4b.Def_D1Bound5_Prove2MeTransfer_scannerSlice_0e6edae852c4c39173ab
import Definitions.hex_a2.hex_4d.Def_D1Bound5_Prove2MeTransfer_scannerSlice_7860bd32a2f8e0db473f
import Definitions.hex_cb.hex_48.Def_D1Bound5_Prove2MeTransfer_scannerSlice_dd42d37d19317fad09f4
import Definitions.hex_7f.hex_a2.Def_D1Bound5_Prove2MeTransfer_scannerSlice_cb4a641cd51f742cbeb6
import Definitions.hex_8e.hex_66.Def_D1Bound5_Prove2MeTransfer_scannerSlice_f8d307a6504048d3f261
import Definitions.hex_10.hex_4c.Def_D1Bound5_Prove2MeTransfer_scannerSlice_3ed172ed4f050c2d7078
import Init

namespace D1Bound5.Prove2MeTransfer
set_option maxRecDepth 100000
set_option maxHeartbeats 0

noncomputable def rowData_07647d30aaf7d017_part01 : List (Nat × List Nat) :=
(_root_.List.append _root_.D1Bound5.Prove2MeTransfer.scannerSlice_ac776017aa47deca4e88 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.scannerSlice_0e6edae852c4c39173ab (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.scannerSlice_7860bd32a2f8e0db473f (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.scannerSlice_dd42d37d19317fad09f4 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.scannerSlice_cb4a641cd51f742cbeb6 (_root_.List.append _root_.D1Bound5.Prove2MeTransfer.scannerSlice_f8d307a6504048d3f261 _root_.D1Bound5.Prove2MeTransfer.scannerSlice_3ed172ed4f050c2d7078))))))

end D1Bound5.Prove2MeTransfer


