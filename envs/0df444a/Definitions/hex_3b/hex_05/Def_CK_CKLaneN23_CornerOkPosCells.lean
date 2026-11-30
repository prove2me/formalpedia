-- Prove2me | Definitions.hex_3b.hex_05.Def_CK_CKLaneN23_CornerOkPosCells
-- name    : CK_CKLaneN23_CornerOkPosCells
-- status  : Definition
-- author  : @tianyipeng
-- created : 2026-10-12T13:43:38.634981+00:00
-- url     : https://prove2.me/theorems/3b057a60-b869-4084-a923-adb307f0435d
-- title:
--   Courtade–Kumar proof module `CKLaneN23.CornerOkPosCells` (transplant)
-- statement:
--   Verbatim transplant of the Lean module `CKLaneN23.CornerOkPosCells` of the machine-checked proof of the general Courtade–Kumar theorem (the most informative Boolean function conjecture), so that the complete proof can be verified on this platform.
--
--   It is the original source with only two mechanical changes. Imports of project modules are redirected to their transplanted bundles `Definitions.Def_CK_*`. Declarations that already exist in earlier platform definition bundles of this mission are removed, and those bundles are imported instead, so every constant keeps a single platform identity.
--
--   The module contains both definitions and the lemmas proved alongside them in the source. They are kept together so the transplant stays faithful and every proof is re-checked by the server.
--
--   Source: Z. Chen, A. Gohari, A. Javanmard, H. Lin, V. Mirrokni, C. Nair, D. P. Woodruff, *A Proof of the Most Informative Boolean Function Conjecture*, arXiv:2609.24931 (2026). Lean development: https://github.com/dpwoodru/general-courtade-kumar-lean (Apache-2.0), module `CKLaneN23.CornerOkPosCells` from release v1.0 (`sources_v3.tar.zst`).
-- source:
--   arXiv:2609.24931; https://github.com/dpwoodru/general-courtade-kumar-lean release v1.0, module CKLaneN23.CornerOkPosCells (browse copy where available: https://github.com/dpwoodru/general-courtade-kumar-lean/blob/04b6fc3f75b10c3c43702a883ddf888b0608a9a0/browse/CKLaneN23/CornerOkPosCells.lean)

import Definitions.hex_6b.hex_7b.Def_CK_CKLaneN23_PosCell_C0_0
import Definitions.hex_64.hex_68.Def_CK_CKLaneN23_PosCell_C0_1
import Definitions.hex_1f.hex_54.Def_CK_CKLaneN23_PosCell_C0_2
import Definitions.hex_46.hex_66.Def_CK_CKLaneN23_PosCell_C0_3
import Definitions.hex_83.hex_d0.Def_CK_CKLaneN23_PosCell_C0_4
import Definitions.hex_e1.hex_98.Def_CK_CKLaneN23_PosCell_C0_5
import Definitions.hex_c1.hex_e2.Def_CK_CKLaneN23_PosCell_C0_6
import Definitions.hex_49.hex_06.Def_CK_CKLaneN23_PosCell_C0_7
import Definitions.hex_05.hex_56.Def_CK_CKLaneN23_PosCell_C0_8
import Definitions.hex_8a.hex_c5.Def_CK_CKLaneN23_PosCell_C0_9
import Definitions.hex_c6.hex_b0.Def_CK_CKLaneN23_PosCell_C0_10
import Definitions.hex_0c.hex_d3.Def_CK_CKLaneN23_PosCell_C0_11
import Definitions.hex_e9.hex_11.Def_CK_CKLaneN23_PosCell_C0_12
import Definitions.hex_88.hex_1d.Def_CK_CKLaneN23_PosCell_C0_13
import Definitions.hex_49.hex_9b.Def_CK_CKLaneN23_PosCell_C0_14
import Definitions.hex_d7.hex_d1.Def_CK_CKLaneN23_PosCell_C0_15
import Definitions.hex_4f.hex_e6.Def_CK_CKLaneN23_PosCell_C1_0
import Definitions.hex_61.hex_84.Def_CK_CKLaneN23_PosCell_C1_1
import Definitions.hex_39.hex_57.Def_CK_CKLaneN23_PosCell_C1_2
import Definitions.hex_73.hex_20.Def_CK_CKLaneN23_PosCell_C1_3
import Definitions.hex_74.hex_2d.Def_CK_CKLaneN23_PosCell_C1_4
import Definitions.hex_5b.hex_d9.Def_CK_CKLaneN23_PosCell_C1_5
import Definitions.hex_d3.hex_46.Def_CK_CKLaneN23_PosCell_C1_6
import Definitions.hex_24.hex_9a.Def_CK_CKLaneN23_PosCell_C1_7
import Definitions.hex_d9.hex_d1.Def_CK_CKLaneN23_PosCell_C1_8
import Definitions.hex_d7.hex_21.Def_CK_CKLaneN23_PosCell_C1_9
import Definitions.hex_85.hex_37.Def_CK_CKLaneN23_PosCell_C1_10
import Definitions.hex_62.hex_13.Def_CK_CKLaneN23_PosCell_C1_11
import Definitions.hex_ab.hex_0b.Def_CK_CKLaneN23_PosCell_C1_12
import Definitions.hex_2e.hex_a1.Def_CK_CKLaneN23_PosCell_C1_13
import Definitions.hex_43.hex_d1.Def_CK_CKLaneN23_PosCell_C1_14
import Definitions.hex_9d.hex_a6.Def_CK_CKLaneN23_PosCell_C1_15
import Definitions.hex_83.hex_c5.Def_CK_CKLaneN23_PosCell_C2_0
import Definitions.hex_16.hex_eb.Def_CK_CKLaneN23_PosCell_C2_1
import Definitions.hex_d6.hex_02.Def_CK_CKLaneN23_PosCell_C2_2
import Definitions.hex_e3.hex_b5.Def_CK_CKLaneN23_PosCell_C2_3
import Definitions.hex_b5.hex_5e.Def_CK_CKLaneN23_PosCell_C2_4
import Definitions.hex_c7.hex_62.Def_CK_CKLaneN23_PosCell_C2_5
import Definitions.hex_2e.hex_a5.Def_CK_CKLaneN23_PosCell_C2_6
import Definitions.hex_c1.hex_33.Def_CK_CKLaneN23_PosCell_C2_7
import Definitions.hex_85.hex_80.Def_CK_CKLaneN23_PosCell_C2_8
import Definitions.hex_69.hex_0c.Def_CK_CKLaneN23_PosCell_C2_9
import Definitions.hex_e0.hex_f4.Def_CK_CKLaneN23_PosCell_C2_10
import Definitions.hex_1d.hex_99.Def_CK_CKLaneN23_PosCell_C2_11
import Definitions.hex_79.hex_7a.Def_CK_CKLaneN23_PosCell_C2_12
import Definitions.hex_5b.hex_18.Def_CK_CKLaneN23_PosCell_C2_13
import Definitions.hex_00.hex_54.Def_CK_CKLaneN23_PosCell_C2_14
import Definitions.hex_03.hex_7f.Def_CK_CKLaneN23_PosCell_C2_15
import Definitions.hex_29.hex_43.Def_CK_CKLaneN23_PosCell_C3_0
import Definitions.hex_9b.hex_b8.Def_CK_CKLaneN23_PosCell_C3_1
import Definitions.hex_4b.hex_6a.Def_CK_CKLaneN23_PosCell_C3_2
import Definitions.hex_66.hex_3b.Def_CK_CKLaneN23_PosCell_C3_3
import Definitions.hex_0e.hex_9e.Def_CK_CKLaneN23_PosCell_C3_4
import Definitions.hex_a8.hex_3a.Def_CK_CKLaneN23_PosCell_C3_5
import Definitions.hex_0c.hex_f8.Def_CK_CKLaneN23_PosCell_C3_6
import Definitions.hex_bc.hex_3e.Def_CK_CKLaneN23_PosCell_C3_7
import Definitions.hex_0f.hex_96.Def_CK_CKLaneN23_PosCell_C3_8
import Definitions.hex_f2.hex_59.Def_CK_CKLaneN23_PosCell_C3_9
import Definitions.hex_47.hex_9a.Def_CK_CKLaneN23_PosCell_C3_10
import Definitions.hex_14.hex_08.Def_CK_CKLaneN23_PosCell_C3_11
import Definitions.hex_15.hex_ef.Def_CK_CKLaneN23_PosCell_C3_12
import Definitions.hex_4a.hex_98.Def_CK_CKLaneN23_PosCell_C3_13
import Definitions.hex_6c.hex_7f.Def_CK_CKLaneN23_PosCell_C3_14
import Definitions.hex_94.hex_ce.Def_CK_CKLaneN23_PosCell_C3_15
import Definitions.hex_13.hex_d2.Def_CK_CKLaneN23_PosCell_C4_0
import Definitions.hex_0f.hex_7c.Def_CK_CKLaneN23_PosCell_C4_1
import Definitions.hex_35.hex_94.Def_CK_CKLaneN23_PosCell_C4_2
import Definitions.hex_a4.hex_33.Def_CK_CKLaneN23_PosCell_C4_3
import Definitions.hex_d0.hex_98.Def_CK_CKLaneN23_PosCell_C4_4
import Definitions.hex_c5.hex_36.Def_CK_CKLaneN23_PosCell_C4_5
import Definitions.hex_3f.hex_64.Def_CK_CKLaneN23_PosCell_C4_6
import Definitions.hex_ec.hex_55.Def_CK_CKLaneN23_PosCell_C4_7
import Definitions.hex_54.hex_e9.Def_CK_CKLaneN23_PosCell_C4_8
import Definitions.hex_a0.hex_4f.Def_CK_CKLaneN23_PosCell_C4_9
import Definitions.hex_d4.hex_c3.Def_CK_CKLaneN23_PosCell_C4_10
import Definitions.hex_f7.hex_e2.Def_CK_CKLaneN23_PosCell_C4_11
import Definitions.hex_96.hex_4c.Def_CK_CKLaneN23_PosCell_C4_12
import Definitions.hex_79.hex_cb.Def_CK_CKLaneN23_PosCell_C4_13
import Definitions.hex_2d.hex_03.Def_CK_CKLaneN23_PosCell_C4_14
import Definitions.hex_39.hex_f6.Def_CK_CKLaneN23_PosCell_C4_15
import Definitions.hex_6e.hex_86.Def_CK_CKLaneN23_PosCell_C5_0
import Definitions.hex_b0.hex_b5.Def_CK_CKLaneN23_PosCell_C5_1
import Definitions.hex_ab.hex_02.Def_CK_CKLaneN23_PosCell_C5_2
import Definitions.hex_13.hex_68.Def_CK_CKLaneN23_PosCell_C5_3
import Definitions.hex_69.hex_3c.Def_CK_CKLaneN23_PosCell_C5_4
import Definitions.hex_bc.hex_61.Def_CK_CKLaneN23_PosCell_C5_5
import Definitions.hex_a9.hex_47.Def_CK_CKLaneN23_PosCell_C5_6
import Definitions.hex_64.hex_31.Def_CK_CKLaneN23_PosCell_C5_7
import Definitions.hex_5f.hex_ae.Def_CK_CKLaneN23_PosCell_C5_8
import Definitions.hex_1e.hex_0a.Def_CK_CKLaneN23_PosCell_C5_9
import Definitions.hex_0a.hex_6b.Def_CK_CKLaneN23_PosCell_C5_10
import Definitions.hex_3e.hex_51.Def_CK_CKLaneN23_PosCell_C5_11
import Definitions.hex_e1.hex_70.Def_CK_CKLaneN23_PosCell_C5_12
import Definitions.hex_60.hex_4e.Def_CK_CKLaneN23_PosCell_C5_13
import Definitions.hex_b7.hex_93.Def_CK_CKLaneN23_PosCell_C5_14
import Definitions.hex_d2.hex_b8.Def_CK_CKLaneN23_PosCell_C5_15
import Definitions.hex_9e.hex_d9.Def_CK_CKLaneN23_PosCell_C6_0
import Definitions.hex_d5.hex_d1.Def_CK_CKLaneN23_PosCell_C6_1
import Definitions.hex_9a.hex_99.Def_CK_CKLaneN23_PosCell_C6_2
import Definitions.hex_bf.hex_ff.Def_CK_CKLaneN23_PosCell_C6_3
import Definitions.hex_37.hex_8f.Def_CK_CKLaneN23_PosCell_C6_4
import Definitions.hex_23.hex_5f.Def_CK_CKLaneN23_PosCell_C6_5
import Definitions.hex_55.hex_7b.Def_CK_CKLaneN23_PosCell_C6_6
import Definitions.hex_79.hex_9a.Def_CK_CKLaneN23_PosCell_C6_7
import Definitions.hex_7f.hex_d0.Def_CK_CKLaneN23_PosCell_C6_8
import Definitions.hex_1f.hex_44.Def_CK_CKLaneN23_PosCell_C6_9
import Definitions.hex_cb.hex_f8.Def_CK_CKLaneN23_PosCell_C6_10
import Definitions.hex_c8.hex_d5.Def_CK_CKLaneN23_PosCell_C6_11
import Definitions.hex_e0.hex_04.Def_CK_CKLaneN23_PosCell_C6_12
import Definitions.hex_23.hex_27.Def_CK_CKLaneN23_PosCell_C6_13
import Definitions.hex_fb.hex_66.Def_CK_CKLaneN23_PosCell_C6_14
import Definitions.hex_6c.hex_c7.Def_CK_CKLaneN23_PosCell_C6_15
import Definitions.hex_0f.hex_c2.Def_CK_CKLaneN23_PosCell_C7_0
import Definitions.hex_58.hex_b7.Def_CK_CKLaneN23_PosCell_C7_1
import Definitions.hex_69.hex_51.Def_CK_CKLaneN23_PosCell_C7_2
import Definitions.hex_12.hex_36.Def_CK_CKLaneN23_PosCell_C7_3
import Definitions.hex_00.hex_3a.Def_CK_CKLaneN23_PosCell_C7_4
import Definitions.hex_39.hex_b7.Def_CK_CKLaneN23_PosCell_C7_5
import Definitions.hex_da.hex_93.Def_CK_CKLaneN23_PosCell_C7_6
import Definitions.hex_96.hex_e3.Def_CK_CKLaneN23_PosCell_C7_7
import Definitions.hex_d5.hex_39.Def_CK_CKLaneN23_PosCell_C7_8
import Definitions.hex_c5.hex_c5.Def_CK_CKLaneN23_PosCell_C7_9
import Definitions.hex_22.hex_a6.Def_CK_CKLaneN23_PosCell_C7_10
import Definitions.hex_41.hex_13.Def_CK_CKLaneN23_PosCell_C7_11
import Definitions.hex_01.hex_06.Def_CK_CKLaneN23_PosCell_C7_12
import Definitions.hex_11.hex_9f.Def_CK_CKLaneN23_PosCell_C7_13
import Definitions.hex_ac.hex_e9.Def_CK_CKLaneN23_PosCell_C7_14
import Definitions.hex_2c.hex_2b.Def_CK_CKLaneN23_PosCell_C7_15

-- ===== source module CKLaneN23.CornerOkPosCells =====
section

/-!
# CKLaneN23.CornerOkPosCells — the corner positivity check `posCheckC = true` from its 128 cells

Each `cell_j_k : boxCell j k = true` is an independent `decide +kernel` evaluation (module
`CKLaneN23.PosCell.C<j>_<k>`); `posRow_of_cells` / `posCheckC_of_rows` (CKLaneN23.CPosSplit) are
Boolean bookkeeping only.  (Lane N23b)
-/

namespace CKLaneN23.CT

theorem pos_ok : posCheckC = true :=
  posCheckC_of_rows (forall_lt_8 (P := fun j => posRow j = true)
    (posRow_of_cells 0 (forall_lt_16 (P := fun k => boxCell 0 k = true)
      cell_0_0 cell_0_1 cell_0_2 cell_0_3 cell_0_4 cell_0_5 cell_0_6 cell_0_7 cell_0_8 cell_0_9 cell_0_10 cell_0_11 cell_0_12 cell_0_13 cell_0_14 cell_0_15))
    (posRow_of_cells 1 (forall_lt_16 (P := fun k => boxCell 1 k = true)
      cell_1_0 cell_1_1 cell_1_2 cell_1_3 cell_1_4 cell_1_5 cell_1_6 cell_1_7 cell_1_8 cell_1_9 cell_1_10 cell_1_11 cell_1_12 cell_1_13 cell_1_14 cell_1_15))
    (posRow_of_cells 2 (forall_lt_16 (P := fun k => boxCell 2 k = true)
      cell_2_0 cell_2_1 cell_2_2 cell_2_3 cell_2_4 cell_2_5 cell_2_6 cell_2_7 cell_2_8 cell_2_9 cell_2_10 cell_2_11 cell_2_12 cell_2_13 cell_2_14 cell_2_15))
    (posRow_of_cells 3 (forall_lt_16 (P := fun k => boxCell 3 k = true)
      cell_3_0 cell_3_1 cell_3_2 cell_3_3 cell_3_4 cell_3_5 cell_3_6 cell_3_7 cell_3_8 cell_3_9 cell_3_10 cell_3_11 cell_3_12 cell_3_13 cell_3_14 cell_3_15))
    (posRow_of_cells 4 (forall_lt_16 (P := fun k => boxCell 4 k = true)
      cell_4_0 cell_4_1 cell_4_2 cell_4_3 cell_4_4 cell_4_5 cell_4_6 cell_4_7 cell_4_8 cell_4_9 cell_4_10 cell_4_11 cell_4_12 cell_4_13 cell_4_14 cell_4_15))
    (posRow_of_cells 5 (forall_lt_16 (P := fun k => boxCell 5 k = true)
      cell_5_0 cell_5_1 cell_5_2 cell_5_3 cell_5_4 cell_5_5 cell_5_6 cell_5_7 cell_5_8 cell_5_9 cell_5_10 cell_5_11 cell_5_12 cell_5_13 cell_5_14 cell_5_15))
    (posRow_of_cells 6 (forall_lt_16 (P := fun k => boxCell 6 k = true)
      cell_6_0 cell_6_1 cell_6_2 cell_6_3 cell_6_4 cell_6_5 cell_6_6 cell_6_7 cell_6_8 cell_6_9 cell_6_10 cell_6_11 cell_6_12 cell_6_13 cell_6_14 cell_6_15))
    (posRow_of_cells 7 (forall_lt_16 (P := fun k => boxCell 7 k = true)
      cell_7_0 cell_7_1 cell_7_2 cell_7_3 cell_7_4 cell_7_5 cell_7_6 cell_7_7 cell_7_8 cell_7_9 cell_7_10 cell_7_11 cell_7_12 cell_7_13 cell_7_14 cell_7_15)))

end CKLaneN23.CT

end


