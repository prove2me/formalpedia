-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg31098
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:42:17.09795+00:00
-- url     : https://prove2.me/submissions/98a104ce-26d1-4a7c-8a8d-e64b4bd6e8e9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_aa.hex_ba.Thm_OAI_UniversalTensorSquare_sg8
import Theorems.hex_2f.hex_3d.Thm_OAI_UniversalTensorSquare_sg4748
import Theorems.hex_11.hex_c5.Thm_OAI_UniversalTensorSquare_sg9684

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [10,9,6,6,4,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [6,5,2,2,1,1,1,1,1,1] [8,3,3,3,2,2] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg8 _root_.OAI.UniversalTensorSquare.sg4748
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9684

end UniversalTensorSquare
end
end OAI
