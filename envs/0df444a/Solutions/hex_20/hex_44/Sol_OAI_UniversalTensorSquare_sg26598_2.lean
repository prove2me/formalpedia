-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg26598
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T05:39:31.676536+00:00
-- url     : https://prove2.me/submissions/a0b6a96b-a6a5-4855-87c9-cf14ff85d3a0

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_90.hex_c0.Thm_OAI_UniversalTensorSquare_sg25
import Theorems.hex_6b.hex_4a.Thm_OAI_UniversalTensorSquare_sg5488
import Theorems.hex_2b.hex_02.Thm_OAI_UniversalTensorSquare_sg6907

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,8,7,4,3,2,1,1,1,1,1,1,1,1,1,1] := by
  have h12 : RowSquare [7,5,3,2,1,1,1,1,1,1] [12,3,2,2,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg25 _root_.OAI.UniversalTensorSquare.sg5488
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg6907

end UniversalTensorSquare
end
end OAI
