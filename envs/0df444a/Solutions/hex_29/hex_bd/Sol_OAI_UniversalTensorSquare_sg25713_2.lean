-- Prove2me | solution 2 for OAI.UniversalTensorSquare.sg25713
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-18T07:52:15.618571+00:00
-- url     : https://prove2.me/submissions/a48803aa-4e2f-40cf-9a55-1637432523a8

import Mathlib
import Definitions.hex_e0.hex_55.Def_OAIQ259US007
import Theorems.hex_b8.hex_ea.Thm_OAI_UniversalTensorSquare_rowSquare_join
import Theorems.hex_46.hex_17.Thm_OAI_UniversalTensorSquare_sg6735
import Theorems.hex_7b.hex_42.Thm_OAI_UniversalTensorSquare_sg55
import Theorems.hex_b6.hex_32.Thm_OAI_UniversalTensorSquare_sg4747

set_option linter.all false

namespace OAI
noncomputable section
namespace UniversalTensorSquare
open Saxl Saxl.Columns Saxl.Balance

theorem _root_.solution : RowSquare [12,10,4,3,2,2,2,2,2,2,1,1] [9,7,5,5,4,4,3,3,3] := by
  have h12 : RowSquare [7,6,3,2,1,1,1,1,1,1,1,1] [6,6,6,3,1,1,1,1,1] :=
    rowSquare_join (by unfold RowJoin; decide) _root_.OAI.UniversalTensorSquare.sg6735 _root_.OAI.UniversalTensorSquare.sg55
  exact rowSquare_join (by unfold RowJoin; decide) h12 _root_.OAI.UniversalTensorSquare.sg4747

end UniversalTensorSquare
end
end OAI
