-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg24538
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:35:40.670991+00:00
-- url     : https://prove2.me/submissions/5ecc4c1d-5c3b-4dc3-b4db-7f385bfa05a9

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_c4.hex_15.Thm_OAI_UniversalTensorSquare_sg4
import Theorems.hex_d7.hex_b2.Thm_OAI_UniversalTensorSquare_sg5423
import Theorems.hex_eb.hex_1b.Thm_OAI_UniversalTensorSquare_sg9348

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [8,8,5,5,4,4,3,2,2,1,1] := by
  have h12 : RowSquare [7,5,2,1,1,1,1,1,1,1] [4,4,4,3,3,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg4 _root_.OAI.UniversalTensorSquare.sg5423
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg9348

end UniversalTensorSquare
end
end OAI
